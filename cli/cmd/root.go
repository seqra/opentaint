package cmd

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/utils/log"
	"github.com/seqra/opentaint/internal/version"
	"github.com/spf13/cobra"
	"github.com/spf13/pflag"
	"github.com/spf13/viper"
)

const experimentalFlagName = "experimental"

var (
	toolVersion      bool
	experimentalMode bool
)

// out is the global output printer used by all commands for user-facing output.
// It is configured in PersistentPreRun after logging is set up.
var out = output.New()

// updateHintCh receives an update hint message if a new version is available.
var updateHintCh = make(chan string, 1)

var rootCmd = &cobra.Command{
	Use:           "opentaint",
	Short:         "Find vulnerabilities in Java, Kotlin, and Go projects",
	Long:          "OpenTaint is a taint analysis engine for Java, Kotlin, and Go projects.\n\nQuick start:\n  # Scan the project in the current directory\n  opentaint scan . -o .opentaint/results/report.sarif\n\n  # List the findings\n  opentaint summary .opentaint/results/report.sarif --show-findings",
	SilenceErrors: true,
	SilenceUsage:  true,

	PersistentPreRun: func(cmd *cobra.Command, args []string) {
		initConfig(cmd)

		applyExperimentalFlagVisibility(cmd.Root(), experimentalMode)

		if err := log.SetUpLogs(); err != nil {
			out.Fatal("Failed to set up logging", err)
		}
		if err := out.Configure(globals.Config.Output.Color, globals.Config.Output.Quiet); err != nil {
			out.FatalErr(err)
		}
		out.SetDebug(globals.Config.Output.Debug)
		warnRenamedCommand(cmd)
		warnRenamedFlags(cmd)

		// Reconcile install-tier version marker if needed (lightweight: a few Stat calls).
		utils.ReconcileInstallMarker()

		// Start async update check (non-blocking, at most once per day).
		// Skip for the update command itself: the running process holds the OLD
		// version, so the check would queue an "update available" hint for the
		// version the user is in the process of installing.
		if !globals.Config.Output.Quiet && cmd.Name() != "update" {
			go checkForUpdateAsync()
		}
	},
	PersistentPostRun: func(cmd *cobra.Command, args []string) {
		select {
		case hint := <-updateHintCh:
			out.Blank()
			out.Print(hint)
		default:
		}
	},
	Run: func(cmd *cobra.Command, args []string) {
		if toolVersion {
			fmt.Printf("opentaint version %s\n", version.GetVersion())
		} else {
			_ = cmd.Help()
		}
	},
}

func Execute() {
	requireKnownSubcommands(rootCmd)
	requireKnownHelpTopic(rootCmd)
	cmd, err := rootCmd.ExecuteC()
	if err != nil {
		out.ErrorErr(err)
		var unknown *unknownCommandError
		if errors.As(err, &unknown) {
			// `opentaint help <typo>` fails in the help command, and the usage is the one of the group.
			cmd = unknown.group
			if commands := unknown.suggestions(); len(commands) > 0 {
				fmt.Fprintf(os.Stderr, "Did you mean %s?\n", output.JoinOr(commands))
			}
		}
		fmt.Fprintf(os.Stderr, "Run `%s --help` for usage\n", usageCommandPath(cmd))
		os.Exit(1)
	}
}

// usageCommandPath is the command whose help explains a usage error of cmd: the new command for
// an alias of a renamed command. The commands and their hooks report the errors of a run
// themselves, so the errors that reach Execute are errors of usage.
func usageCommandPath(cmd *cobra.Command) string {
	if newPath := cmd.Annotations[renamedTo]; newPath != "" {
		return newPath
	}
	return cmd.CommandPath()
}

// helpFlagUsage describes --help. Cobra adds its own --help, "help for <command>", only to a
// command that has none, so the persistent --help of the root replaces it in every command.
const helpFlagUsage = "Show help message"

func init() {
	configureExperimentalFlagVisibility()
	configureHelpWrap()

	rootCmd.PersistentFlags().StringVar(&globals.ConfigFile, "config", "", "Path to a config file")
	rootCmd.PersistentFlags().BoolVar(&experimentalMode, experimentalFlagName, false, "Show experimental and hidden flags")
	_ = rootCmd.PersistentFlags().MarkHidden(experimentalFlagName)

	rootCmd.PersistentFlags().BoolP("help", "h", false, helpFlagUsage)
	rootCmd.Flags().BoolVarP(&toolVersion, "version", "v", false, "Print the version information")

	rootCmd.PersistentFlags().BoolVarP(&globals.Config.Output.Debug, "debug", "d", false, "Show debug output")
	_ = viper.BindPFlag("output.debug", rootCmd.PersistentFlags().Lookup("debug"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Output.Color, "color", "auto", "Color mode: auto, always, or never")
	_ = viper.BindPFlag("output.color", rootCmd.PersistentFlags().Lookup("color"))

	rootCmd.PersistentFlags().BoolVarP(&globals.Config.Output.Quiet, "quiet", "q", false, "Hide spinners and progress bars, and do not stream the analyzer output")
	_ = viper.BindPFlag("output.quiet", rootCmd.PersistentFlags().Lookup("quiet"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Analyzer.Version, "analyzer-version", globals.AnalyzerBindVersion, "Analyzer version to use")
	_ = rootCmd.PersistentFlags().MarkHidden("analyzer-version")
	_ = viper.BindPFlag("analyzer.version", rootCmd.PersistentFlags().Lookup("analyzer-version"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Autobuilder.Version, "autobuilder-version", globals.AutobuilderBindVersion, "Autobuilder version to use")
	_ = rootCmd.PersistentFlags().MarkHidden("autobuilder-version")
	_ = viper.BindPFlag("autobuilder.version", rootCmd.PersistentFlags().Lookup("autobuilder-version"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Rules.Version, "rules-version", globals.RulesBindVersion, "Built-in ruleset version to use")
	_ = rootCmd.PersistentFlags().MarkHidden("rules-version")
	_ = viper.BindPFlag("rules.version", rootCmd.PersistentFlags().Lookup("rules-version"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.GoServer.Version, "go-server-version", globals.GoServerBindVersion, "Go server version to use")
	_ = rootCmd.PersistentFlags().MarkHidden("go-server-version")
	_ = viper.BindPFlag("go_server.version", rootCmd.PersistentFlags().Lookup("go-server-version"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.GoServer.Binary, "go-server-binary", "", "Path to a local Go server binary to use instead of downloading one")
	_ = rootCmd.PersistentFlags().MarkHidden("go-server-binary")
	_ = viper.BindPFlag("go_server.binary", rootCmd.PersistentFlags().Lookup("go-server-binary"))

	rootCmd.PersistentFlags().IntVar(&globals.Config.Java.Version, "java-version", globals.DefaultJavaVersion, "Java version to compile projects with when no system Java is found")
	_ = viper.BindPFlag("java.version", rootCmd.PersistentFlags().Lookup("java-version"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Github.Token, "github-token", "", "GitHub token for downloading releases")
	_ = rootCmd.PersistentFlags().MarkHidden("github-token")
	_ = viper.BindPFlag("github.token", rootCmd.PersistentFlags().Lookup("github-token"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Owner, "owner", globals.RepoOwner, "Owner of the GitHub repository to download releases from")
	_ = rootCmd.PersistentFlags().MarkHidden("owner")
	_ = viper.BindPFlag("owner", rootCmd.PersistentFlags().Lookup("owner"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Repo, "repo", globals.RepoName, "GitHub repository to download releases from")
	_ = rootCmd.PersistentFlags().MarkHidden("repo")
	_ = viper.BindPFlag("repo", rootCmd.PersistentFlags().Lookup("repo"))

	rootCmd.PersistentFlags().BoolVar(&globals.Config.SkipVerify, "skip-verify", false, "Skip SHA256 checksum verification of downloaded artifacts")
	_ = viper.BindPFlag("skip-verify", rootCmd.PersistentFlags().Lookup("skip-verify"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Analyzer.JarPath, "analyzer-jar", "", "Path to a local analyzer JAR to use instead of downloading one")
	_ = rootCmd.PersistentFlags().MarkHidden("analyzer-jar")
	_ = viper.BindPFlag("analyzer.jar_path", rootCmd.PersistentFlags().Lookup("analyzer-jar"))

	rootCmd.PersistentFlags().StringVar(&globals.Config.Autobuilder.JarPath, "autobuilder-jar", "", "Path to a local autobuilder JAR to use instead of downloading one")
	_ = rootCmd.PersistentFlags().MarkHidden("autobuilder-jar")
	_ = viper.BindPFlag("autobuilder.jar_path", rootCmd.PersistentFlags().Lookup("autobuilder-jar"))
}

func initConfig(cmd *cobra.Command) {
	bindScanFlags(cmd)

	if globals.ConfigFile != "" {
		viper.SetConfigFile(globals.ConfigFile)
	}

	viper.SetEnvPrefix("opentaint")
	viper.SetEnvKeyReplacer(strings.NewReplacer(".", "_"))
	viper.AutomaticEnv() // read in environment variables that match
	// AutomaticEnv reads only the keys that a flag or the config file names. rules.only and
	// rules.exclude apply also to the commands without --rule-id and --exclude-rule-id.
	_ = viper.BindEnv("rules.only")
	_ = viper.BindEnv("rules.exclude")

	// Without --config there is no file to read, and ReadInConfig fails on that alone.
	if err := viper.ReadInConfig(); err != nil && globals.ConfigFile != "" {
		out.Fatal(fmt.Sprintf("Failed to read the config file `%s`", globals.ConfigFile), err)
	}
	if err := viper.Unmarshal(&globals.Config); err != nil {
		out.Fatal("Failed to read the config", err)
	}
}

func bindScanFlags(cmd *cobra.Command) {
	for key, name := range map[string]string{
		"scan.timeout":         "timeout",
		"scan.ruleset":         "ruleset",
		"scan.max_memory":      "max-memory",
		"scan.code_flow_limit": "code-flow-limit",
		"rules.only":           "rule-id",
		"rules.exclude":        "exclude-rule-id",
	} {
		f := cmd.Flags().Lookup(name)
		switch {
		case f == nil:
		case f.Value.Type() == "stringArray":
			_ = viper.BindFlagValue(key, stringArrayFlag{f})
		default:
			_ = viper.BindPFlag(key, f)
		}
	}
}

// stringArrayFlag binds a repeatable flag to viper, which reads a list only from a flag of the
// stringSlice type. A stringArray flag writes its values in the same form.
type stringArrayFlag struct{ flag *pflag.Flag }

func (f stringArrayFlag) HasChanged() bool    { return f.flag.Changed }
func (f stringArrayFlag) Name() string        { return f.flag.Name }
func (f stringArrayFlag) ValueString() string { return f.flag.Value.String() }
func (f stringArrayFlag) ValueType() string   { return "stringSlice" }

// addConfigFields appends config fields to a SectionBuilder if PrintConfig annotation is set.
func addConfigFields(cmd *cobra.Command, sb *output.SectionBuilder) {
	if cmd.Annotations != nil && cmd.Annotations["PrintConfig"] == "true" {
		if globals.Config.Output.Debug {
			sb.FieldNode("Log level", "debug")
			if viper.ConfigFileUsed() != "" {
				sb.FieldNode("Config file", viper.ConfigFileUsed())
			}
			if globals.LogPath != "" {
				sb.FieldNode("Log", globals.LogPath)
			}
		}
	}
}

func configureExperimentalFlagVisibility() {
	defaultHelpFunc := rootCmd.HelpFunc()
	defaultUsageFunc := rootCmd.UsageFunc()

	rootCmd.SetHelpFunc(func(cmd *cobra.Command, args []string) {
		applyExperimentalFlagVisibility(cmd.Root(), experimentalMode)
		warnRenamedCommand(cmd)
		defaultHelpFunc(cmd, args)
	})
	rootCmd.SetUsageFunc(func(cmd *cobra.Command) error {
		applyExperimentalFlagVisibility(cmd.Root(), experimentalMode)
		return defaultUsageFunc(cmd)
	})
}

func applyExperimentalFlagVisibility(root *cobra.Command, enabled bool) {
	if !enabled || root == nil {
		return
	}

	visitCommandTree(root, func(cmd *cobra.Command) {
		setFlagSetHidden(cmd.LocalFlags(), false)
		setFlagSetHidden(cmd.PersistentFlags(), false)
	})
}

func visitCommandTree(root *cobra.Command, visit func(*cobra.Command)) {
	if root == nil {
		return
	}

	visit(root)
	for _, child := range root.Commands() {
		visitCommandTree(child, visit)
	}
}

func setFlagSetHidden(flags *pflag.FlagSet, hidden bool) {
	if flags == nil {
		return
	}

	flags.VisitAll(func(flag *pflag.Flag) {
		if !isRenamedFlag(flag) {
			flag.Hidden = hidden
		}
	})
}

// checkForUpdateAsync checks for a newer version in the background, throttled to once per day.
func checkForUpdateAsync() {
	currentVersion := version.GetVersion()
	if currentVersion == "dev" || strings.HasPrefix(currentVersion, "dev-") {
		return
	}

	opentaintHome, err := utils.GetOpenTaintHome()
	if err != nil {
		return
	}

	cacheFile := filepath.Join(opentaintHome, ".last-update-check")

	if info, err := os.Stat(cacheFile); err == nil {
		if time.Since(info.ModTime()) < 24*time.Hour {
			data, err := os.ReadFile(cacheFile)
			if err == nil {
				latestVersion := strings.TrimSpace(string(data))
				if latestVersion != "" {
					cmp, err := version.CompareVersions(currentVersion, latestVersion)
					if err == nil && cmp < 0 {
						updateHintCh <- utils.UpdateHint(latestVersion)
					}
				}
			}
			return
		}
	}

	latestVersion, _, err := utils.GetLatestRelease(globals.Config.Owner, globals.Config.Repo, globals.Config.Github.Token)
	if err != nil {
		return
	}

	_ = os.WriteFile(cacheFile, []byte(latestVersion), 0o644)

	cmp, err := version.CompareVersions(currentVersion, latestVersion)
	if err == nil && cmp < 0 {
		updateHintCh <- utils.UpdateHint(latestVersion)
	}
}
