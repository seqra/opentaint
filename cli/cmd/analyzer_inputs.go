package cmd

import (
	"errors"
	"fmt"
	"time"

	"github.com/seqra/opentaint/internal/loadreport"
	"github.com/seqra/opentaint/internal/models"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/utils/log"
	"github.com/spf13/cobra"
)

func addDataflowModelsFlag(cmd *cobra.Command, paths *[]string) {
	cmd.Flags().StringArrayVar(paths, "dataflow-models", nil,
		"Dataflow models: a model project, compiled models, or a directory of them (repeatable)")
	addDeprecatedFlagAlias(cmd.Flags(), "dataflow-models", "dataflow-approximations")
}

func addPassthroughModelsFlag(cmd *cobra.Command, paths *[]string) {
	cmd.Flags().StringArrayVar(paths, "passthrough-models", nil,
		"Pass-through models: a YAML file or a directory of them (repeatable)")
	addDeprecatedFlagAlias(cmd.Flags(), "passthrough-models", "passthrough-approximations")
}

// checkTimeout rejects a timeout under one second. The analyzer takes the timeout in whole
// seconds, and none of them as no limit.
func checkTimeout(timeout time.Duration) error {
	if timeout < time.Second {
		return fmt.Errorf("invalid --timeout value `%s`, use 1s or more", utils.ShortDuration(timeout))
	}
	return nil
}

// checkModelInputs stops the command when a dataflow model path holds no models. It builds
// nothing, so it runs with the other input checks, before the long steps. The analyzer reports
// the pass-through models it could not load.
func checkModelInputs(dataflow []string) {
	for _, path := range dataflow {
		if err := models.Check(path); err != nil {
			out.Blank()
			fail("Failed to load the dataflow models", err, modelProjectSuggestions(err)...)
		}
	}
}

// compileDataflowModels returns the dataflow models in paths: the class directories of the Java
// models and the Go model projects. It compiles a Java model project when its inputs change.
func compileDataflowModels(paths []string, analyzerJarPath string) *models.Models {
	if len(paths) == 0 {
		return &models.Models{}
	}

	absPaths := make([]string, 0, len(paths))
	for _, modelPath := range paths {
		absPaths = append(absPaths, log.AbsPathOrExit(modelPath, "dataflow-models"))
	}

	builder := newModelBuilder(analyzerJarPath, "Compiling model projects")
	found, err := models.ResolveAll(absPaths, builder)
	builder.step.Finish(err)
	if err != nil {
		fail("Failed to load the dataflow models", err, modelBuildLogSuggestions(err)...)
	}
	return found
}

// addDataflowModels passes the dataflow models to the analyzer.
func addDataflowModels(b *AnalyzerBuilder, found *models.Models) {
	for _, classDir := range found.JavaClassDirs {
		b.AddDataflowApproximations(classDir)
	}
	for _, goModelDir := range found.GoModelDirs {
		b.AddGoModel(goModelDir)
	}
}

// modelProjectSuggestions returns the next steps for a model path that needs a model project.
func modelProjectSuggestions(err error) []output.Suggestion {
	var needed *models.ProjectNeededError
	if !errors.As(err, &needed) {
		return nil
	}

	// The project goes in the model path itself, except for classes, which a project can not
	// take in: their models have to be written anew, in Java.
	if needed.Reason == models.PlainClasses {
		return []output.Suggestion{javaModelInitStep("<model-project>")}
	}
	return []output.Suggestion{{
		Description: "To create a model project, run:",
		Command:     fmt.Sprintf("opentaint model init %s --language <language> --dependency <library>", utils.ShellQuote(needed.Path)),
	}}
}

// javaModelInitStep returns the step that creates a Java model project at projectArg.
func javaModelInitStep(projectArg string) output.Suggestion {
	return output.Suggestion{
		Description: "To create a model project, run:",
		Command:     fmt.Sprintf("opentaint model init %s --language java --dependency <group:artifact:version>", projectArg),
	}
}

// addPassthroughModels adds the pass-through models, and the analyzer writes how it loaded them
// to reportPath.
func addPassthroughModels(b *AnalyzerBuilder, paths []string, reportPath string) {
	for _, passthrough := range paths {
		b.AddPassthroughApproximations(log.AbsPathOrExit(passthrough, "passthrough-models"))
	}
	b.SetPassthroughLoadReportPath(reportPath)
}

// readPassthroughLoadReport returns the report that the analyzer wrote about the pass-through
// models, or nil when there is none: no models were given, or the analyzer failed before it.
func readPassthroughLoadReport(path string) *loadreport.PassThroughLoadReport {
	if path == "" {
		return nil
	}
	report, err := loadreport.ReadPassThroughLoadReport(path)
	if err != nil {
		output.LogInfof("No pass-through model load report: %v", err)
		return nil
	}
	return report
}
