package cmd

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/loadreport"
	"github.com/seqra/opentaint/internal/rules"
	"github.com/seqra/opentaint/internal/sarif"
	"github.com/seqra/opentaint/internal/validation"
	"github.com/seqra/opentaint/internal/version"

	"github.com/seqra/opentaint/internal/utils/project"
	"github.com/spf13/cobra"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/utils/java"
	"github.com/seqra/opentaint/internal/utils/log"
)

type ScanConfig struct {
	UserProjectPath           string
	ProjectModelPath          string
	SarifReportPath           string
	SemgrepCompatibilitySarif bool
	Severity                  []string
	Ruleset                   []string
	DryRun                    bool
	Recompile                 bool
	LogFile                   string
	RuleID                    []string
	PassthroughModels         []string
	DataflowModels            []string
	TrackExternalMethods      bool
	IterationLimit            int

	DebugFactReachabilitySarif            bool
	DebugRunAnalysisOnSelectedEntryPoints string
	ExpandRuleRefs                        bool
}

var scanFlags ScanConfig

type RulesetType struct {
	Path    string
	Builtin bool
}

const (
	dryRunScanProjectModelPath   = "opentaint-scan-dry-run/project-model"
	dryRunRuleLoadReportFileName = "opentaint-rule-load-report.dry-run.json"
)

type scanPlan struct {
	absProjectModel string
	// projectCachePath is the cache of the project, which holds absProjectModel. It is empty for
	// --project-model and for a dry run that finds no cached project model.
	projectCachePath string
	needsCompilation bool
	cacheLock        *utils.FileLock
}

func (p scanPlan) title() string {
	if p.needsCompilation {
		return "OpenTaint Compile and Scan"
	}
	return "OpenTaint Scan"
}

var scanCmd = &cobra.Command{
	Use:   "scan [<source-path>]",
	Short: "Scan a Java, Kotlin, or Go project for vulnerabilities",
	Long:  "Build a Java, Kotlin, or Go project and scan it for vulnerabilities.\n\nArguments:\n  [<source-path>]  Project root (default: the current directory)",
	Example: `  # Scan the project in the current directory
  opentaint scan . -o .opentaint/results/report.sarif

  # Scan a large project with more memory and time
  opentaint scan . --max-memory 16G --timeout 20m

  # Add your own rules and dataflow models to the built-in ones
  opentaint scan . --ruleset builtin --ruleset .opentaint/rules \
    --dataflow-models .opentaint/dataflow`,
	Args:        cobra.MaximumNArgs(1),
	Annotations: map[string]string{"PrintConfig": "true"},
	Run: func(cmd *cobra.Command, args []string) {
		if scanFlags.DebugRunAnalysisOnSelectedEntryPoints != "" {
			out.Warn("On Spring projects, this method is added to the auto-discovered entry points, not used to restrict them")
		}
		runScan(cmd, prepareScanConfig(scanFlags, args))
	},
}

func prepareScanConfig(cfg ScanConfig, args []string) ScanConfig {
	if len(args) > 0 && cfg.ProjectModelPath != "" {
		fail("Cannot use both <source-path> and --project-model", nil, scanSteps(cfg,
			output.Suggestion{Description: "To scan the sources, run:", Command: currentScanBuilder(cfg, args[0]).Build()},
			output.Suggestion{
				Description: "To scan the project model, run:",
				Command:     currentScanBuilder(cfg, "").WithProjectModel(cfg.ProjectModelPath).Build(),
			},
		)...)
	}
	if cfg.Recompile && cfg.ProjectModelPath != "" {
		out.Fatalf("Cannot use --recompile with --project-model")
	}
	if len(args) > 0 {
		cfg.UserProjectPath = args[0]
	} else {
		cfg.UserProjectPath = "."
	}
	return cfg
}

func init() {
	rootCmd.AddCommand(scanCmd)
	addScanFlags(scanCmd)
	addRuleIDFlag(scanCmd)
	addEntryPointsFlag(scanCmd)
}

// entryPointsUsage describes the --entry-points flag of scan and test rule reachability.
const entryPointsUsage = "Start analysis from a fully qualified method such as com.example.Class#method, or '*' for every method"

func addEntryPointsFlag(cmd *cobra.Command) {
	cmd.Flags().StringVar(&scanFlags.DebugRunAnalysisOnSelectedEntryPoints, "entry-points", "", entryPointsUsage)
	_ = cmd.Flags().MarkHidden("entry-points")
}

func addRuleIDFlag(cmd *cobra.Command) {
	cmd.Flags().StringArrayVar(&scanFlags.RuleID, "rule-id", nil, "Run only the rule with this ID (repeatable)")
}

func addScanFlags(cmd *cobra.Command) {
	cmd.Flags().DurationVarP(&globals.Config.Scan.Timeout, "timeout", "t", 900*time.Second, "Analysis timeout (e.g. 30m, 1h)")

	cmd.Flags().StringArrayVar(&scanFlags.Ruleset, "ruleset", []string{"builtin"}, "Rules file or directory, or builtin for the built-in ruleset (repeatable)")

	cmd.Flags().BoolVar(&scanFlags.SemgrepCompatibilitySarif, "semgrep-compatibility-sarif", true, "Use Semgrep-style dotted rule IDs in the SARIF report")
	cmd.Flags().StringVarP(&scanFlags.SarifReportPath, "output", "o", "", "Path to the SARIF report (default: .opentaint/results/report.sarif in the project)")

	cmd.Flags().StringArrayVar(&scanFlags.Severity, "severity", []string{"warning", "error"}, "Run only the rules of this severity: note, warning, or error (repeatable)")
	cmd.Flags().StringVar(&globals.Config.Scan.MaxMemory, "max-memory", "8G", "Maximum analyzer heap size (e.g. 8G, 1024m)")
	cmd.Flags().Int64Var(&globals.Config.Scan.CodeFlowLimit, "code-flow-limit", 0, "Maximum number of code flows per finding (0 = unlimited)")
	cmd.Flags().BoolVar(&scanFlags.DryRun, "dry-run", false, "Validate inputs and show what would run without compiling or scanning")
	cmd.Flags().BoolVar(&scanFlags.Recompile, "recompile", false, "Rebuild the project even if a cached project model exists")
	cmd.Flags().StringVar(&scanFlags.ProjectModelPath, "project-model", "", "Path to a compiled project model to scan")
	cmd.Flags().StringVar(&scanFlags.LogFile, "log-file", "", logFileUsage)

	addPassthroughModelsFlag(cmd, &scanFlags.PassthroughModels)

	addDataflowModelsFlag(cmd, &scanFlags.DataflowModels)

	cmd.Flags().BoolVar(&scanFlags.TrackExternalMethods, "track-external-methods", false, "Write external-method coverage files next to the SARIF report")

	cmd.Flags().IntVar(&scanFlags.IterationLimit, "iteration-limit", 0, "Cap the iterative-deepening fact depth at N field accessors (0 = unlimited)")
}

// currentScanBuilder returns a builder pre-populated with the user's current scan flags.
func currentScanBuilder(cfg ScanConfig, sourcePath string) *utils.OpentaintCommandBuilder {
	b := utils.NewScanCommand(sourcePath).
		WithOutput(cfg.SarifReportPath).
		WithTimeout(globals.Config.Scan.Timeout).
		WithMaxMemory(globals.Config.Scan.MaxMemory).
		WithCodeFlowLimit(globals.Config.Scan.CodeFlowLimit).
		WithRuleset(cfg.Ruleset).
		WithSemgrepCompatibility(cfg.SemgrepCompatibilitySarif).
		WithRuleID(cfg.RuleID).
		WithPassthroughModels(cfg.PassthroughModels).
		WithDataflowModels(cfg.DataflowModels).
		WithTrackExternalMethods(cfg.TrackExternalMethods).
		WithIterationLimit(cfg.IterationLimit)
	if !isDefaultSeverity(cfg.Severity) {
		b.WithSeverity(cfg.Severity)
	}
	return b
}

func isDefaultSeverity(sev []string) bool {
	return len(sev) == 2 && sev[0] == "warning" && sev[1] == "error"
}

// scanSteps returns steps, the next steps that run scan, for a scan. Test rule reachability runs
// a scan too, and there such a step would run another command.
func scanSteps(cfg ScanConfig, steps ...output.Suggestion) []output.Suggestion {
	if cfg.DebugFactReachabilitySarif {
		return nil
	}
	return steps
}

func runScan(cmd *cobra.Command, cfg ScanConfig) {
	userProjectPath := filepath.Clean(cfg.UserProjectPath)
	absUserProjectRoot := log.AbsPathOrExit(userProjectPath, "project path")

	if !utils.IsSupportedArch() {
		out.Fatalf("Unsupported architecture `%s`, OpenTaint runs on amd64 and arm64", utils.GetArch())
	}

	if cfg.ProjectModelPath == "" {
		if validation.IsProjectModel(absUserProjectRoot) {
			fail(fmt.Sprintf("`%s` is a project model, not a source project", userProjectPath), nil, scanSteps(cfg, output.Suggestion{
				Description: "To scan the project model, run:",
				Command:     currentScanBuilder(cfg, "").WithProjectModel(cfg.UserProjectPath).Build(),
			})...)
		}
		// The check names the path as the user wrote it. It resolves it against the current
		// directory, as the absolute path is.
		if err := validation.ValidateSourceProject(userProjectPath); err != nil {
			out.FatalErr(err)
		}
	}

	plan := resolveScanPlan(cfg, absUserProjectRoot)
	defer func() {
		if plan.cacheLock != nil {
			plan.cacheLock.Unlock()
		}
	}()
	if cfg.ProjectModelPath != "" && !validation.IsProjectModel(plan.absProjectModel) {
		out.Fatalf("No project model at `%s`", cfg.ProjectModelPath)
	}

	if !cfg.DryRun {
		activateLoggingForProject(cfg.LogFile, absUserProjectRoot)
	}

	absProjectModelPath := plan.absProjectModel

	// rulesetPaths are the absolute paths of the rulesets, and customRulesets are the paths of the
	// custom ones as the user wrote them.
	var rulesets []RulesetType
	var rulesetPaths, customRulesets []string
	for _, ruleset := range cfg.Ruleset {
		r := RulesetType{Builtin: ruleset == "builtin"}
		if r.Builtin {
			var err error
			if r.Path, err = utils.GetRulesPath(globals.Config.Rules.Version); err != nil {
				fail("Failed to find the built-in ruleset", err)
			}
		} else {
			r.Path = log.AbsPathOrExit(ruleset, "ruleset")
			customRulesets = append(customRulesets, ruleset)
		}
		rulesets = append(rulesets, r)
		rulesetPaths = append(rulesetPaths, r.Path)
	}

	sarifReportPath := cfg.SarifReportPath
	switch {
	case sarifReportPath != "":
	case cfg.ProjectModelPath != "":
		sarifReportPath = utils.ProjectModelSarifReportPath(cfg.ProjectModelPath)
	default:
		sarifReportPath = utils.DefaultSarifReportPath(userProjectPath)
	}
	absSarifReportPath := log.AbsPathOrExit(sarifReportPath, "output")

	sourceRoot := absUserProjectRoot
	if !plan.needsCompilation {
		var err error
		if sourceRoot, err = project.GetSourceRoot(absProjectModelPath); err != nil {
			fail("Failed to read the source root of the project model", err)
		}
	}

	loadReportDir, err := utils.GetProjectLogPath(absUserProjectRoot)
	if err != nil {
		fail("Failed to prepare the rule load report", err)
	}
	ruleLoadReportPath := filepath.Join(loadReportDir, dryRunRuleLoadReportFileName)
	if !cfg.DryRun {
		if ruleLoadReportPath, err = loadreport.RuleLoadReportPathIn(loadReportDir); err != nil {
			fail("Failed to prepare the rule load report", err)
		}
		if err = utils.RemoveIfExists(ruleLoadReportPath); err != nil {
			fail(fmt.Sprintf("Failed to remove the old rule load report `%s`", ruleLoadReportPath), err)
		}
	}

	printScanInfo(cmd, plan, ruleLoadReportPath, absUserProjectRoot, rulesets)

	maxMemory, err := validation.ValidateScanInputs(userProjectPath, absProjectModelPath, customRulesets, cfg.Severity, globals.Config.Scan.MaxMemory, !plan.needsCompilation)
	if err == nil {
		err = checkTimeout(globals.Config.Scan.Timeout)
	}
	if err != nil {
		out.Blank()
		out.FatalErr(err)
	}
	checkModelInputs(cfg.DataflowModels)

	if cfg.DryRun {
		out.Blank()
		skipped := "the scan"
		if plan.needsCompilation {
			skipped = "the build and scan"
		}
		runDryRun(skipped, "scan the project")
		return
	}

	// Go projects: the analyzer starts a go-ssa-server process, and that server
	// runs the `go` toolchain. The decision about the Go wiring occurs here,
	// after the --dry-run return and before the compile and the analyzer
	// download. Thus a dry run causes no side effects, and a Go-only scan with
	// no `go` toolchain fails fast, not after a long compile.
	//
	// For a source scan, sourceRoot is the live source tree. For a
	// --project-model scan, it is the sourceRoot from project.yaml. Thus the
	// detection covers both paths. For a precompiled model, the recorded source
	// root must still exist on disk with its go.mod. If it does not, the
	// detection finds no languages.
	//
	// The `go` preflight does not depend on the --go-server-binary override,
	// because go-ssa-server always runs `go`. It applies when Go is detected.
	// If Go is the only language, the command stops with an error. If other
	// languages are present, the command shows a warning and does not do the
	// Go wiring. The resolution of the binary occurs later (see
	// resolveGoServerEnv), after the compile. Thus a missing `go` is reported
	// before the long compile runs.
	needGoServer := goServerRequired(sourceRoot)

	if slices.Contains(cfg.Ruleset, "builtin") {
		if _, err := utils.EnsureRulesPath(out); err != nil {
			fail("Failed to prepare the built-in ruleset", err)
		}
	}

	analyzerJarPath := requireAnalyzer()
	// The models compile in less time than the project, so an error in them comes first.
	dataflowModels := compileDataflowModels(cfg.DataflowModels, analyzerJarPath)

	if plan.needsCompilation {
		autobuilderJarPath, compileJavaRunner := requireAutobuilder()

		// Wipe any residue from a prior crashed compile before writing new output.
		if plan.projectCachePath != "" {
			if err := os.RemoveAll(plan.absProjectModel); err != nil {
				fail("Failed to prepare the project model cache", err)
			}
		}

		if err := out.RunWithSpinner("Compiling project model", func() error {
			return compile(absUserProjectRoot, plan.absProjectModel, autobuilderJarPath, compileJavaRunner)
		}); err != nil {
			if plan.projectCachePath != "" {
				_ = os.RemoveAll(plan.absProjectModel)
			}
			fail("Failed to compile the project", err, scanSteps(cfg, output.Suggestion{
				Description: "If the required Java is missing, set JAVA_HOME or scan in a container instead:",
				Command:     utils.BuildScanCommandWithDocker(currentScanBuilder(cfg, ""), absUserProjectRoot, absSarifReportPath, cfg.Ruleset),
			})...)
		}

		// Mark the cache as valid, then downgrade to a reader so other scans
		// can run the analyzer against the freshly-compiled model in parallel.
		if plan.projectCachePath != "" {
			if err := utils.MarkCompileComplete(plan.projectCachePath); err != nil {
				_ = os.RemoveAll(plan.absProjectModel)
				fail("Failed to mark the project model as complete", err)
			}
			if err := plan.cacheLock.Downgrade(); err != nil {
				output.LogInfof("Cache lock downgrade failed, continuing under exclusive: %v", err)
			}
		}
	}

	if err := utils.EnsureParentDir(absSarifReportPath); err != nil {
		fail("Failed to create the output directory", err)
	}

	nativeBuilder := NewAnalyzerBuilder().
		SetProject(filepath.Join(absProjectModelPath, "project.yaml")).
		SetOutputDir(filepath.Dir(absSarifReportPath)).
		SetSarifFileName(filepath.Base(absSarifReportPath)).
		SetSarifCodeFlowLimit(globals.Config.Scan.CodeFlowLimit).
		SetSarifToolVersion(utils.ArtifactDisplayVersion(globals.ArtifactByKind("analyzer"))).
		SetSarifToolSemanticVersion(version.GetVersion()).
		SetSarifUriBase(sourceRoot + string(filepath.Separator)).
		SetIfdsAnalysisTimeout(int64(globals.Config.Scan.Timeout / time.Second)).
		SetRuleLoadReportPath(ruleLoadReportPath).
		EnablePartialFingerprints()
	if cfg.SemgrepCompatibilitySarif {
		nativeBuilder.EnableSemgrepCompatibility()
	}
	for _, severity := range cfg.Severity {
		nativeBuilder.AddSeverity(severity)
	}
	for _, path := range rulesetPaths {
		nativeBuilder.AddRuleSet(path)
	}
	if maxMemory != "" {
		nativeBuilder.SetMaxMemory(maxMemory)
	}
	ruleIDs := cfg.RuleID
	if cfg.ExpandRuleRefs && len(ruleIDs) > 0 {
		ruleIDs = rules.ExpandRuleIDs(ruleIDs, rulesetPaths)
	}
	for _, ruleID := range ruleIDs {
		nativeBuilder.AddRuleID(ruleID)
	}
	var passthroughReportPath string
	if len(cfg.PassthroughModels) > 0 {
		if passthroughReportPath, err = loadreport.PassthroughLoadReportPathIn(loadReportDir); err != nil {
			fail("Failed to prepare the pass-through model load report", err)
		}
		addPassthroughModels(nativeBuilder, cfg.PassthroughModels, passthroughReportPath)
	}
	if cfg.TrackExternalMethods {
		nativeBuilder.SetTrackExternalMethods(true)
	}
	if cfg.IterationLimit > 0 {
		nativeBuilder.SetIterationLimit(int64(cfg.IterationLimit))
	}
	if cfg.DebugFactReachabilitySarif {
		nativeBuilder.EnableDebugFactReachabilitySarif()
	}
	if cfg.DebugRunAnalysisOnSelectedEntryPoints != "" {
		nativeBuilder.SetDebugRunAnalysisOnSelectedEntryPoints(cfg.DebugRunAnalysisOnSelectedEntryPoints)
	}

	nativeBuilder.SetJarPath(analyzerJarPath)
	addDataflowModels(nativeBuilder, dataflowModels)

	// Go projects: get the go-ssa-server binary (a download, or the
	// --go-server-binary override) and give its absolute path to the analyzer
	// in GOIR_SERVER_BINARY. The needGoServer decision occurred early, after
	// the --dry-run return, where the `go` preflight ran. This block only
	// resolves the binary and sets the env. A scan with no Go, and a polyglot
	// scan where `go` was missing, keep goServerEnv nil. Then
	// WithExtraEnv(nil) does nothing and those runs do not change.
	var goServerEnv map[string]string
	if needGoServer {
		goServerEnv = resolveGoServerEnv()
	}

	analyzerJavaRunner := requireAnalyzerJava(goServerEnv)

	// A report left by an earlier scan would pass for the result of this one when the analyzer
	// fails before it writes a report.
	if err := utils.RemoveIfExists(absSarifReportPath); err != nil {
		fail("Failed to remove the old SARIF report", err)
	}

	analyzerFail := runAnalyzer("Analyzing project", nativeBuilder, analyzerJavaRunner)

	ruleLoadReport, ruleLoadErr := loadreport.ReadRuleLoadReport(ruleLoadReportPath)
	var runErrors []loadreport.Problem
	if ruleLoadReport != nil {
		runErrors = ruleLoadReport.Errors
	}
	// The analyzer skips the analysis and writes no SARIF report after an error of the run.
	runStopped := len(runErrors) > 0 && analyzerFail == nil
	var report *sarif.Report
	if runStopped {
		analyzerFail = &analyzer.Error{ExitCode: 1, Message: runErrors[0].Message}
	} else if report, err = validation.ValidateSarifOutput(absSarifReportPath); err != nil {
		output.LogInfof("Scan output validation failed: %v", err)
		if analyzerFail == nil {
			// Analyzer reported success but produced no valid SARIF — treat as failure.
			out.Error("The analyzer wrote no valid SARIF report", err)
			analyzerFail = &analyzer.Error{ExitCode: 1, Message: "scan output validation failed"}
		}
	}
	// The run errors are the last lines, so a block that would show nothing else is left out.
	showRuleLoading := ruleLoadReport != nil && (len(runErrors) == 0 || ruleLoadReport.HasProblems())
	passthroughReport := readPassthroughLoadReport(passthroughReportPath)
	if report != nil || showRuleLoading || passthroughReport != nil {
		out.Blank()
	}
	readFailed := false
	if ruleLoadErr != nil {
		output.LogInfof("Failed to read the rule load report: %v", ruleLoadErr)
		if analyzerFail == nil {
			out.Error("Failed to read the rule load report", ruleLoadErr)
			analyzerFail = &analyzer.Error{ExitCode: 1, Message: "rule load report read failed"}
			readFailed = true
		}
	}
	if showRuleLoading {
		ruleLoadReport.Print(out)
	}
	if passthroughReport != nil {
		if showRuleLoading {
			out.Blank()
		}
		passthroughReport.Print(out)
	}
	if len(runErrors) > 0 {
		out.Blank()
	}
	loadreport.PrintErrors(out, runErrors)

	var suggestions []output.Suggestion
	if runStopped {
		suggestions = stoppedRunSuggestions(ruleLoadReport, ruleLoadReportPath)
	} else if analyzerFail != nil {
		suggestions = analyzerFailureSuggestions(analyzerFail, nativeBuilder.LogsFile(), globals.Config.Scan.Timeout, globals.Config.Scan.MaxMemory)
	}
	if report != nil {
		var extraOutputs []any
		reachabilityTracePath := filepath.Join(filepath.Dir(absSarifReportPath), "debug-ifds-fact-reachability.sarif")
		if cfg.DebugFactReachabilitySarif && utils.PathExists(reachabilityTracePath) {
			extraOutputs = append(extraOutputs, out.FieldItem("Reachability trace", reachabilityTracePath))
		}
		if ruleLoadReport != nil && (ruleLoadReport.HasProblems() || globals.Config.Output.Debug) {
			extraOutputs = append(extraOutputs, out.FieldItem("Rule load report", ruleLoadReportPath))
		}
		if passthroughReport != nil && (passthroughReport.HasProblems() || globals.Config.Output.Debug) {
			extraOutputs = append(extraOutputs, out.FieldItem("Pass-through model load report", passthroughReportPath))
		}
		if showRuleLoading || passthroughReport != nil || readFailed {
			out.Blank()
		}
		summary, _ := printSarifSummary(report, absSarifReportPath, sarif.Filters{}, sarif.ListingOptions{MaxNestingLevel: -1}, extraOutputs...)
		if analyzerFail == nil {
			out.Blank()
			switch {
			case cfg.DebugFactReachabilitySarif:
				out.Successf("Reachability analysis completed")
			case summary.TotalFindings > 0:
				out.Successf("Scan completed")
			default:
				out.Successf("Scan completed with no %s findings", strings.Join(cfg.Severity, " or "))
			}
		}
		switch {
		case cfg.DebugFactReachabilitySarif:
		case summary.TotalFindings > 0:
			suggestions = append(suggestions, output.Suggestion{
				Description: "To view the findings, run:",
				Command:     utils.NewSummaryCommand(sarifReportPath).WithShowFindings().Build(),
			})
		case analyzerFail == nil && isDefaultSeverity(cfg.Severity):
			suggestions = append(suggestions, output.Suggestion{
				Description: "To also check note-level rules, run:",
				Command:     noteSeverityScanCommand(cfg),
			})
		}
	}
	if analyzerFail != nil {
		out.FailureSuggestions(suggestions...)
		os.Exit(analyzerFail.ExitCode)
	}
	out.Suggestions(suggestions...)
}

// noteSeverityScanCommand returns the scan that also runs the note-level rules. It keeps the
// default severities, so that its report holds every finding of this scan too.
func noteSeverityScanCommand(cfg ScanConfig) string {
	sourcePath := cfg.UserProjectPath
	if cfg.ProjectModelPath != "" {
		sourcePath = ""
	}
	b := currentScanBuilder(cfg, sourcePath).WithSeverity([]string{"note", "warning", "error"})
	if cfg.ProjectModelPath != "" {
		b.WithProjectModel(cfg.ProjectModelPath)
	}
	return b.Build()
}

func resolveScanPlan(cfg ScanConfig, absUserProjectRoot string) scanPlan {
	if cfg.ProjectModelPath != "" {
		return scanPlan{
			absProjectModel: log.AbsPathOrExit(filepath.Clean(cfg.ProjectModelPath), "project model path"),
		}
	}

	if cfg.DryRun {
		// A dry run reuses the cache as the scan does, but it neither creates nor locks it.
		if !cfg.Recompile {
			if cachePath, err := utils.ProjectCachePath(absUserProjectRoot); err == nil && utils.IsCachedModelComplete(cachePath) {
				return scanPlan{
					absProjectModel:  utils.CachedProjectModelPath(cachePath),
					projectCachePath: cachePath,
				}
			}
		}
		return scanPlan{
			absProjectModel:  filepath.Join(os.TempDir(), dryRunScanProjectModelPath),
			needsCompilation: true,
		}
	}

	projectCachePath, err := utils.GetProjectCachePath(absUserProjectRoot)
	if err != nil {
		out.Fatal("Failed to create the project model cache", err)
	}

	cachedModelPath := utils.CachedProjectModelPath(projectCachePath)
	cacheLockPath := utils.CacheLockPath(projectCachePath)

	// Fast path: if we're not forced to recompile and the cache looks
	// complete on disk, take a shared lock and re-check under the lock.
	if !cfg.Recompile && utils.IsCachedModelComplete(projectCachePath) {
		sharedLock, sharedErr := utils.TryLockShared(cacheLockPath)
		if sharedErr == nil {
			if utils.IsCachedModelComplete(projectCachePath) {
				output.LogDebugf("Reusing cached model at: %s", cachedModelPath)
				return scanPlan{
					absProjectModel:  cachedModelPath,
					projectCachePath: projectCachePath,
					cacheLock:        sharedLock,
				}
			}
			// Marker vanished between the outer check and the lock
			// (writer raced ahead of us). Fall through to compile path.
			sharedLock.Unlock()
		} else if sharedErr != utils.ErrLocked {
			out.Fatal("Failed to lock the project model cache", sharedErr)
		}
		// sharedErr == ErrLocked means a writer holds the cache; we're about
		// to ask for exclusive below, which will also fail with ErrLocked —
		// ReadLockMeta below will surface which command is holding it.
	}

	cacheLock, lockErr := utils.TryLockExclusive(
		cacheLockPath,
		utils.LockMeta{PID: os.Getpid(), Command: "compile", Project: absUserProjectRoot},
	)
	if lockErr == utils.ErrLocked {
		// Readers don't stamp metadata (empty LockMeta); writers do. Use that
		// to distinguish an in-progress compile from an in-progress analyze.
		if meta, _ := utils.ReadLockMeta(cacheLockPath); meta.PID != 0 {
			out.Fatalf("Another command is compiling this project")
		}
		out.Fatalf("Another scan is analyzing this project")
	}
	if lockErr != nil {
		out.Fatal("Failed to lock the project model cache", lockErr)
	}

	return scanPlan{
		absProjectModel:  cachedModelPath,
		projectCachePath: projectCachePath,
		needsCompilation: true,
		cacheLock:        cacheLock,
	}
}

func printScanInfo(cmd *cobra.Command, plan scanPlan, ruleLoadReportPath string, absUserProjectRoot string, rulesets []RulesetType) {
	sb := out.Section(plan.title())
	addConfigFields(cmd, sb)
	if globals.Config.Output.Debug {
		sb.FieldNode("Rule load report", ruleLoadReportPath)
		sb.Line()
	}
	if plan.needsCompilation {
		sb.FieldNode("Project", absUserProjectRoot)
		if plan.projectCachePath != "" {
			sb.FieldNode("Project model", plan.absProjectModel)
		}
	} else {
		sb.FieldNode("Project model", plan.absProjectModel)
	}
	for _, r := range rulesets {
		if r.Builtin {
			rules := healthComponent{
				version: utils.ArtifactVersion(globals.ArtifactByKind("rules")),
				path:    r.Path,
				present: utils.PathExists(r.Path),
			}
			sb.FieldGroup(globals.BuiltinRulesetLabel, componentItems(rules, false)...)
		} else {
			sb.FieldNode("Custom ruleset", r.Path)
		}
	}
	sb.Render()
}

// EnsureGoServerAvailable returns the absolute path of the go-ssa-server
// binary. If the binary is absent, the function downloads the asset for this
// platform. On unix, it sets the executable bits when none is set.
//
// The release tag is the configured go-server version ("go-server/<ver>",
// default globals.GoServerBindVersion). The asset is the platform-specific
// globals.GoServerAssetName() ("go-ssa-server_<GOOS>_<GOARCH>", with ".exe"
// on windows). DownloadGithubReleaseAsset examines the checksums.
//
// This is the public entry point for Go projects and for "opentaint pull".
// The function does not set environment variables.
//
// The --go-server-binary override (globals.Config.GoServer.Binary) has
// priority. With it, the function makes sure that the given path exists,
// converts the path to an absolute path, and returns it. No download, no
// version tag, and no chmod occur. The user-supplied file does not change.
// This is the same behavior as the --analyzer-jar override in
// ensureAnalyzerAvailable().
func EnsureGoServerAvailable() (string, error) {
	if globals.Config.GoServer.Binary != "" {
		info, err := os.Stat(globals.Config.GoServer.Binary)
		if err != nil {
			return "", fmt.Errorf("go-ssa-server binary not found at %s: %w", globals.Config.GoServer.Binary, err)
		}
		if info.IsDir() {
			return "", fmt.Errorf("go-ssa-server path %s is a directory, expected an executable file", globals.Config.GoServer.Binary)
		}
		if runtime.GOOS != "windows" && info.Mode()&0o111 == 0 {
			return "", fmt.Errorf("go-ssa-server binary %s is not executable (run: chmod +x %s)", globals.Config.GoServer.Binary, globals.Config.GoServer.Binary)
		}
		absPath, err := filepath.Abs(globals.Config.GoServer.Binary)
		if err != nil {
			return "", fmt.Errorf("failed to resolve absolute path to the go-ssa-server: %w", err)
		}
		return absPath, nil
	}

	version := globals.Config.GoServer.Version
	if version == "" {
		version = globals.GoServerBindVersion
	}

	assetName := globals.GoServerAssetName()

	goServerPath, err := utils.GetGoServerPath(version)
	if err != nil {
		return "", fmt.Errorf("failed to construct path to the go-ssa-server: %w", err)
	}

	if err := ensureArtifactAvailable("go-ssa-server", version, goServerPath, func() error {
		return utils.DownloadGithubReleaseAsset(globals.Config.Owner, globals.Config.Repo, version, assetName, goServerPath, globals.Config.Github.Token, globals.Config.SkipVerify, out)
	}); err != nil {
		return "", err
	}

	if err := ensureExecutable(goServerPath); err != nil {
		return "", err
	}

	absPath, err := filepath.Abs(goServerPath)
	if err != nil {
		return "", fmt.Errorf("failed to resolve absolute path to the go-ssa-server: %w", err)
	}

	return absPath, nil
}

// ensureExecutable sets the executable bits of the go-ssa-server binary only when none is
// set. A release that root installed has an executable binary that the user cannot chmod.
func ensureExecutable(path string) error {
	if runtime.GOOS == "windows" {
		return nil
	}
	info, err := os.Stat(path)
	if err != nil {
		return fmt.Errorf("failed to check go-ssa-server at %s: %w", path, err)
	}
	if info.Mode()&0o111 != 0 {
		return nil
	}
	if err := os.Chmod(path, info.Mode().Perm()|0o755); err != nil {
		return fmt.Errorf("failed to mark go-ssa-server executable at %s: %w", path, err)
	}
	return nil
}

// goServerRequired reports whether the analyzer needs the go-ssa-server for
// the project at sourceRoot. As a side effect, it does the `go` toolchain
// preflight. If Go is present but `go` is missing, a Go-only project causes
// an error, and a polyglot project causes a warning and a false result. The
// preflight does not depend on the --go-server-binary override, because
// go-ssa-server always runs `go`. If Go is absent, the result is false.
//
// This function is the "decide" half of the Go wiring, and resolveGoServerEnv
// is the "resolve" half. The scan command keeps the two apart. Thus the
// preflight can run before the autobuilder compile (fail fast) and the
// download after it. A caller with no compile step (for example, the rule
// tests) calls the two functions one after the other.
func goServerRequired(sourceRoot string) bool {
	langs := validation.DetectLanguages(sourceRoot)
	if !slices.Contains(langs, "Go") {
		return false
	}
	if _, lookErr := exec.LookPath("go"); lookErr != nil {
		if len(langs) == 1 {
			out.Fatal("A Go project needs the Go toolchain, but `go` was not found on your PATH.\n"+
				"Install Go (https://go.dev/dl/), make sure `go` is on your PATH, and run the command again.", nil)
		}
		out.Warnf("A Go module (go.mod) was found, but `go` is not on your PATH. " +
			"The scan continues with the other detected languages and does not analyze the Go code. " +
			"To analyze Go, install Go (https://go.dev/dl/).")
		return false
	}
	return true
}

// resolveGoServerEnv gets the go-ssa-server binary (a download, or the
// --go-server-binary override) and returns the analyzer env that points
// GOIR_SERVER_BINARY at its absolute path. Call it only when
// goServerRequired returned true.
func resolveGoServerEnv() map[string]string {
	goServerPath, err := EnsureGoServerAvailable()
	if err != nil {
		out.Fatalf("Failed to resolve go-ssa-server: %s", err)
	}
	return map[string]string{"GOIR_SERVER_BINARY": goServerPath}
}

// goServerRequiredForModel does goServerRequired for a compiled project model. It reads the
// source root that the model recorded.
func goServerRequiredForModel(projectModelPath string) bool {
	sourceRoot, err := project.GetSourceRoot(projectModelPath)
	if err != nil {
		out.Fatalf("Failed to parse sourceRoot from project.yaml: %v", err)
	}
	return goServerRequired(sourceRoot)
}

// runAnalyzer runs the analyzer under a spinner named phase, and prints the error of a failed run.
// An analyzer that does not start stops the command.
func runAnalyzer(phase string, builder *AnalyzerBuilder, javaRunner java.JavaRunner) *analyzer.Error {
	var cmdErr *java.JavaCommandError
	// The spinner shows a failed analyzer run as failed, and the error is printed below.
	if err := out.RunWithSpinner(phase, func() error {
		var runErr error
		cmdErr, runErr = javaRunner.ExecuteJavaCommand(builder.BuildNativeCommand(), func(err error) bool {
			if err != nil {
				output.LogDebugf("Analyzer failed: %v", err)
				return false
			}
			return true
		})
		if runErr == nil && cmdErr != nil {
			return cmdErr
		}
		return runErr
	}); err != nil && cmdErr == nil {
		fail("Failed to run the analyzer", err)
	}
	analyzerFail := analyzer.Classify(cmdErr)
	if analyzerFail != nil {
		out.Errorf("%s", analyzerFail.Message)
	}
	return analyzerFail
}
