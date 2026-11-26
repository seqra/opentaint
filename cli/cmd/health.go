package cmd

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/spf13/cobra"
)

// healthFlag is a --<component> flag that prints only the path of the component.
type healthFlag struct {
	component string
	set       *bool
}

// healthFlags are in the order of the output.
var healthFlags []healthFlag

type healthComponent struct {
	name    string
	version string
	path    string
	present bool
}

var healthCmd = &cobra.Command{
	Use:   "health",
	Short: "Show the installed components and their paths",
	Long:  "Show the installed components and their paths.",
	Args:  cobra.NoArgs,
	Run: func(cmd *cobra.Command, args []string) {
		runHealth()
	},
}

func init() {
	rootCmd.AddCommand(healthCmd)
	for _, def := range globals.Artifacts() {
		addHealthFlag(def.Kind, "Print only the "+def.Name+" path")
	}
	addHealthFlag("runtime", "Print only the Java runtime path")
}

func addHealthFlag(component, usage string) {
	healthFlags = append(healthFlags, healthFlag{component, healthCmd.Flags().Bool(component, false, usage)})
}

func runHealth() {
	var requested, all []string
	for _, flag := range healthFlags {
		all = append(all, flag.component)
		if *flag.set {
			requested = append(requested, flag.component)
		}
	}
	if len(requested) == 0 {
		requested = all
	}

	components := make([]healthComponent, 0, len(requested))
	for _, key := range requested {
		components = append(components, resolveHealthComponent(key))
	}

	if len(requested) == 1 {
		c := components[0]
		if c.path != "" {
			fmt.Println(c.path)
		}
		if !c.present {
			if c.path == "" {
				out.Fatalf("%s could not be resolved", c.name)
			}
			out.Fatalf("%s missing at `%s`", c.name, c.path)
		}
		return
	}

	sb := out.Section("OpenTaint Health")
	var missing []string
	for _, c := range components {
		if !c.present {
			missing = append(missing, c.name)
		}
		sb.FieldGroup(c.name, componentItems(c, true)...)
	}
	sb.Render()
	if len(missing) > 0 {
		out.Blank()
		fail("Missing components: "+strings.Join(missing, ", "), nil,
			output.Suggestion{Description: "To download the missing components, run:", Command: "opentaint pull"})
	}
}

// componentItems are the items of a component in a block: its version and its path. A component
// that is not on disk has no path, or, with markMissing, a path that is marked as missing.
func componentItems(c healthComponent, markMissing bool) []any {
	var items []any
	if c.version != "" {
		items = append(items, out.FieldItem("Version", c.version))
	}
	switch {
	case c.present:
		items = append(items, out.FieldItem("Path", c.path))
	case markMissing:
		missing := out.ErrorLabel("missing")
		if c.path != "" {
			missing = c.path + " (" + missing + ")"
		}
		items = append(items, out.FieldItem("Path", missing))
	}
	return items
}

func resolveHealthComponent(key string) healthComponent {
	switch key {
	case "rules":
		return resolveRulesComponent()
	case "runtime":
		return resolveRuntimeComponent()
	default:
		return resolveArtifactComponent(key)
	}
}

// resolveArtifactComponent resolves a downloadable artifact through the standard tiers and the
// dev override.
func resolveArtifactComponent(kind string) healthComponent {
	def := globals.ArtifactByKind(kind)
	path, err := utils.ArtifactPath(def)
	version := utils.ArtifactVersion(def)
	return healthComponent{def.Label(), version, path, err == nil && utils.PathExists(path)}
}

func resolveRulesComponent() healthComponent {
	c := healthComponent{name: globals.BuiltinRulesetLabel, version: utils.ArtifactVersion(globals.ArtifactByKind("rules"))}
	path, err := utils.EnsureRulesPath(out)
	c.path = path
	if err != nil {
		out.Error("Failed to prepare the built-in ruleset", err)
		return c
	}
	c.present = utils.PathExists(path)
	return c
}

func resolveRuntimeComponent() healthComponent {
	c := healthComponent{
		name:    "Runtime",
		version: "Java " + strconv.Itoa(globals.DefaultJavaVersion) + " (builtin)",
	}
	if jre := utils.FindCurrentManagedJRE(); jre != nil {
		c.path = utils.JavaBinaryPath(jre.Path)
		c.present = true
		return c
	}
	if jre := utils.GetInstallJREPath(); jre != "" {
		c.path = utils.JavaBinaryPath(jre)
	}
	return c
}
