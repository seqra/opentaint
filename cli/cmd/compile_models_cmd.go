package cmd

import (
	"fmt"

	"github.com/seqra/opentaint/internal/models"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils/log"
	"github.com/spf13/cobra"
)

var compileModelsOutput string

var compileModelsCmd = &cobra.Command{
	Use:   "models <model-project>",
	Short: "Compile a dataflow model project",
	Long:  "Compile a dataflow model project.\n\nArguments:\n  <model-project>  Model project from `opentaint model init`",
	Args:  cobra.ExactArgs(1),
	Run: func(cmd *cobra.Command, args []string) {
		projectPath := log.AbsPathOrExit(args[0], "model-project")
		checkModelProject(args[0], projectPath)

		outputPath := compileModelsOutput
		if outputPath == "" {
			outputPath = models.BuildDir(projectPath)
		} else {
			if err := models.CheckOutputDir(outputPath); err != nil {
				out.Fatal("Failed to compile the model project", err)
			}
			outputPath = log.AbsPathOrExit(outputPath, "output")
		}

		analyzerJarPath, err := ensureAnalyzerAvailable()
		if err != nil {
			out.Fatal("Failed to get the analyzer", err)
		}

		builder := newModelBuilder(analyzerJarPath, "Compiling model project")
		err = models.Build(projectPath, outputPath, builder)
		builder.step.Finish(err)
		if err != nil {
			fail("Failed to compile the model project", err, modelBuildLogSuggestions(err)...)
		}

		out.Blank()
		out.Section("Model Compile Summary").
			Field("Model project", projectPath).
			Field("Compiled models", outputPath).
			Render()
		suggest("To scan with these models, run:",
			fmt.Sprintf("opentaint scan <source-path> --dataflow-models %s", shellQuote(args[0])))
	},
}

func init() {
	compileCmd.AddCommand(compileModelsCmd)

	compileModelsCmd.Flags().StringVarP(&compileModelsOutput, "output", "o", "",
		"Path to the compiled models (default: <model-project>/.opentaint/build)")
	compileCmd.AddCommand(deprecatedCommand(compileModelsCmd, "opentaint compile approximations", "opentaint compile models"))
}

// checkModelProject stops the command when path is not a model project. It explains a wrong path
// as --dataflow-models does, and suggests init only for a directory that holds nothing yet.
func checkModelProject(path, absPath string) {
	const message = "Failed to compile the model project"
	if err := models.Check(path); err != nil {
		fail(message, err, modelProjectSuggestions(err)...)
	}
	if models.IsProject(absPath) {
		return
	}
	var suggestions []output.Suggestion
	if models.IsEmpty(absPath) {
		suggestions = append(suggestions, output.Suggestion{
			Description: "To create a model project, run:",
			Command:     fmt.Sprintf("opentaint model init %s --dependency <group:artifact:version>", shellQuote(path)),
		})
	}
	fail(message, fmt.Errorf("`%s` is not a model project", path), suggestions...)
}
