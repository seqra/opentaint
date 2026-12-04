package cmd

import (
	"fmt"
	"os"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/spf13/cobra"
)

var (
	pruneDryRun  bool
	pruneYes     bool
	pruneAll     bool
	pruneListAll bool
)

// pruneCategories are the categories of stale artifacts, each with its flag and its title in the
// output, in the order of the output.
var pruneCategories = []struct {
	category utils.PruneCategory
	flag     string
	usage    string
	title    string
	selected bool
}{
	{utils.PruneCategoryArtifacts, "artifacts", "Prune old analyzer, autobuilder, and Go server versions", "Analyzer, autobuilder, and Go server", false},
	{utils.PruneCategoryRules, "rules", "Prune old built-in ruleset versions", globals.BuiltinRulesetLabel, false},
	{utils.PruneCategoryJDK, "jdk", "Prune old JDK and JRE versions", "JDK and JRE", false},
	{utils.PruneCategoryModels, "models", "Prune cached project models", "Cached project models", false},
	{utils.PruneCategoryLogs, "logs", "Prune project log files", "Project logs", false},
	{utils.PruneCategoryInstall, "install", "Prune the components in ~/.opentaint/install", "Installed components", false},
}

// resolveCategories returns the categories that the flags select. --all can not go with a flag
// of a category.
func resolveCategories() (utils.PruneCategory, error) {
	var selected utils.PruneCategory
	var flags []string
	for _, c := range pruneCategories {
		flags = append(flags, "--"+c.flag)
		if c.selected {
			selected |= c.category
		}
	}
	switch {
	case pruneAll && selected != 0:
		return 0, fmt.Errorf("cannot use --all with %s", output.JoinOr(flags))
	case pruneAll:
		return utils.PruneCategoriesAll, nil
	case selected == 0:
		return utils.PruneCategoriesDefault, nil
	}
	return selected, nil
}

var pruneCmd = &cobra.Command{
	Use:   "prune",
	Short: "Remove old component versions, cached project models, and logs",
	Long:  "Remove old component versions, cached project models, and logs from `~/.opentaint`.",
	Example: `  # Remove old component versions and cached project models
  opentaint prune

  # Remove everything, including the logs and the installed components
  opentaint prune --all`,
	Run: func(cmd *cobra.Command, args []string) {
		categories, err := resolveCategories()
		if err != nil {
			out.FatalErr(err)
		}

		pruneLockPath, err := utils.PruneLockPath()
		if err != nil {
			fail("Failed to find the prune lock", err)
		}
		pruneLock, err := utils.TryLockExclusive(pruneLockPath, utils.LockMeta{
			PID:     os.Getpid(),
			Command: "prune",
		})
		if err == utils.ErrLocked {
			fail("Another prune is running", nil)
		}
		if err != nil {
			fail("Failed to take the prune lock", err)
		}
		defer pruneLock.Unlock()

		result, err := utils.ScanForStaleArtifacts(categories)
		if err != nil {
			fail("Failed to find stale artifacts", err)
		}

		warnSkipped(result.Skipped)

		if result.TotalCount == 0 {
			out.Print("No stale artifacts found")
			return
		}

		printStaleArtifacts(result)

		if pruneDryRun {
			out.Blank()
			out.Print("Dry run complete. No files were deleted.")
			command := rerun("dry-run")
			if !pruneYes {
				command += " --yes"
			}
			out.Suggest("To delete these artifacts, run:", command)
			return
		}

		if !pruneYes && !confirm("Delete these artifacts?", "the deletion", "To delete these artifacts, run:", "Prune cancelled") {
			return
		}

		if err := utils.DeleteArtifacts(result.Stale); err != nil {
			fail("Failed to delete the artifacts", err)
		}

		out.Successf("Pruned %s, freed %s", output.Plural(result.TotalCount, "item"), output.FormatSize(result.TotalSize))
		if categories&utils.PruneCategoryInstall != 0 {
			out.Suggest("To restore the removed components, run:", "opentaint pull")
		}
	},
}

const pruneListLimit = 20

// warnSkipped names the cached project models that prune left alone because another command
// holds their lock: a compile, which records its PID, or a scan.
func warnSkipped(skipped []utils.SkippedProject) {
	if len(skipped) == 0 {
		return
	}
	paths := make([]string, len(skipped))
	for i, s := range skipped {
		paths[i] = s.Path
		if s.Meta.PID != 0 {
			paths[i] += fmt.Sprintf(" (PID %d)", s.Meta.PID)
		}
	}
	out.Warn("Skipped "+output.Plural(len(skipped), "cached project model")+" that another process is using", paths...)
	out.Blank()
}

// printStaleArtifacts prints the artifacts grouped by category, with the first pruneListLimit
// paths of each category, or all of them with --list-all.
func printStaleArtifacts(result *utils.PruneResult) {
	sb := out.Section("Stale Artifacts")
	for _, group := range pruneCategories {
		var artifacts []utils.StaleArtifact
		var size int64
		for _, artifact := range result.Stale {
			if artifact.Category == group.category {
				artifacts = append(artifacts, artifact)
				size += artifact.Size
			}
		}
		if len(artifacts) == 0 {
			continue
		}
		var lines []any
		for _, artifact := range artifacts {
			lines = append(lines, fmt.Sprintf("%s - %s", artifact.Path, output.FormatSize(artifact.Size)))
		}
		limit := pruneListLimit
		if pruneListAll {
			limit = 0
		}
		sb.Child(out.GroupItem(out.FieldItem(group.title, itemsAndSize(len(artifacts), size)), output.Truncated(lines, limit)...))
	}
	sb.Line().
		Field("Total", itemsAndSize(result.TotalCount, result.TotalSize)).
		Render()
}

// itemsAndSize formats a number of artifacts and their size: "17 items, 5.6 GB".
func itemsAndSize(count int, size int64) string {
	return output.Plural(count, "item") + ", " + output.FormatSize(size)
}

func init() {
	rootCmd.AddCommand(pruneCmd)

	pruneCmd.Flags().BoolVar(&pruneDryRun, "dry-run", false, "Show what would be deleted without deleting")
	pruneCmd.Flags().BoolVar(&pruneYes, "yes", false, "Skip the confirmation prompt")
	pruneCmd.Flags().BoolVar(&pruneAll, "all", false, "Prune all categories")
	for i := range pruneCategories {
		c := &pruneCategories[i]
		pruneCmd.Flags().BoolVar(&c.selected, c.flag, false, c.usage)
	}
	pruneCmd.Flags().BoolVar(&pruneListAll, "list-all", false, "List every path, not only the first 20 of each category")
}
