package cmd

import (
	"errors"
	"fmt"

	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/models"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/utils/log"
	"github.com/spf13/cobra"
)

var compileModelsOutput string

var compileModelsCmd = &cobra.Command{
	Use:   "models <model-project>",
	Short: "Compile a Java dataflow model project",
	Long:  "Compile a Java dataflow model project.\n\nArguments:\n  <model-project>  Model project from `opentaint model init`",
	Args:  cobra.ExactArgs(1),
	Run: func(cmd *cobra.Command, args []string) {
		projectPath := log.AbsPathOrExit(args[0], "model-project")
		switch lang := checkModelProject(args[0], projectPath); lang {
		case language.Java:
			compileJavaModels(projectPath)
		case language.Go:
			out.Printf("Nothing to compile: the analyzer reads the Go models in `%s` from source", args[0])
		default:
			failUnsupportedLanguage(lang)
		}
		suggestScanWithModels(args[0])
	},
}

// compileJavaModels compiles the Java model project at projectPath.
func compileJavaModels(projectPath string) {
	outputPath := compileModelsOutput
	if outputPath == "" {
		outputPath = models.BuildDir(projectPath)
	} else {
		if err := models.CheckOutputDir(outputPath); err != nil {
			out.Fatal("Failed to compile the model project", err)
		}
		outputPath = log.AbsPathOrExit(outputPath, "output")
	}

	analyzerJarPath := requireAnalyzer()

	builder := newModelBuilder(analyzerJarPath, "Compiling model project")
	err := models.Build(projectPath, outputPath, builder)
	builder.step.Finish(err)
	if err != nil {
		fail("Failed to compile the model project", err, modelBuildLogSuggestions(err)...)
	}

	out.Blank()
	out.Section("Model Compile Summary").
		Field("Model project", projectPath).
		Field("Compiled models", outputPath).
		Render()
}

// suggestScanWithModels suggests the scan that uses the models at projectArg.
func suggestScanWithModels(projectArg string) {
	out.Suggest("To scan with these models, run:",
		fmt.Sprintf("opentaint scan <source-path> --dataflow-models %s", utils.ShellQuote(projectArg)))
}

func init() {
	compileCmd.AddCommand(compileModelsCmd)

	compileModelsCmd.Flags().StringVarP(&compileModelsOutput, "output", "o", "",
		"Path to the compiled models (default: <model-project>/.opentaint/build)")
	compileCmd.AddCommand(deprecatedCommand(compileModelsCmd, "opentaint compile approximations", "opentaint compile models"))
}

// checkModelProject returns the language of the model project at path. It stops the command when
// path is not a model project. It explains a wrong path as --dataflow-models does, and suggests
// init only for a directory that holds nothing yet.
func checkModelProject(path, absPath string) language.Language {
	const message = "Failed to compile the model project"
	if err := models.Check(path); err != nil {
		// Only Java models compile, so the model project to create is a Java one.
		suggestions := modelProjectSuggestions(err)
		var needed *models.ProjectNeededError
		if errors.As(err, &needed) && needed.Reason != models.PlainClasses {
			suggestions = []output.Suggestion{javaModelInitStep(utils.ShellQuote(needed.Path))}
		}
		fail(message, err, suggestions...)
	}
	lang, err := language.DetectProject(path)
	if err != nil {
		out.Fatal(message, err)
	}
	if lang != "" {
		return lang
	}
	var suggestions []output.Suggestion
	if !models.HasFiles(absPath) {
		// Only Java models compile: the analyzer reads the Go models from source.
		suggestions = append(suggestions, javaModelInitStep(utils.ShellQuote(path)))
	}
	fail(message, fmt.Errorf("`%s` is not a model project", path), suggestions...)
	return ""
}
