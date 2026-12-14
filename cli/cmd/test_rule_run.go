package cmd

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/loadreport"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/testmodel"
	"github.com/seqra/opentaint/internal/testproject"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/utils/log"
	"github.com/seqra/opentaint/internal/utils/project"
	"github.com/spf13/cobra"
)

var (
	testRulesRuleset     []string
	testRulesOutputDir   string
	testRulesTimeout     time.Duration
	testRulesMaxMemory   string
	testRulesRuleID      []string
	testRulesDataflow    []string
	testRulesPassthrough []string
)

var testRuleRunCmd = &cobra.Command{
	Use:   "run <test-project-model>",
	Short: "Run rule tests on a compiled test project",
	Long:  "Run rule tests on a compiled test project.\n\nArguments:\n  <test-project-model>  Test project compiled with `opentaint compile`",
	Example: `  # Run the tests with the built-in ruleset
  opentaint test rule run .opentaint/test-compiled/my-rule/sinks

  # Run the tests with a custom ruleset
  opentaint test rule run .opentaint/test-compiled/my-rule/sinks \
    --ruleset .opentaint/rules

  # Run the tests of one rule
  opentaint test rule run .opentaint/test-compiled/my-rule/sinks \
    --rule-id java/security/sqli.yaml:sql-injection`,
	Args: cobra.ExactArgs(1),
	Run: func(cmd *cobra.Command, args []string) {
		runTestProject(args[0], testProjectOptions{
			kind:              ruleTests,
			rulesets:          testRulesRuleset,
			outputDir:         testRulesOutputDir,
			timeout:           testRulesTimeout,
			maxMemory:         testRulesMaxMemory,
			ruleIDs:           testRulesRuleID,
			dataflowModels:    testRulesDataflow,
			passthroughModels: testRulesPassthrough,
		})
	},
}

// testKind is what a test run tests: the rules, with the built-in ruleset, or the dataflow
// models, with the harness rule.
type testKind string

const (
	ruleTests  testKind = "rule"
	modelTests testKind = "model"
)

// title is the kind as the first word of a title or a sentence: Rule or Model.
func (k testKind) title() string {
	return strings.ToUpper(string(k[:1])) + string(k[1:])
}

type testProjectOptions struct {
	kind              testKind
	rulesets          []string
	outputDir         string
	timeout           time.Duration
	maxMemory         string
	ruleIDs           []string
	dataflowModels    []string
	passthroughModels []string
}

const (
	testResultFile = "test-result.json"
	testSarifFile  = "test-results.sarif"
	// harnessRuleDir holds the harness rule of the model tests in the output directory, as a
	// ruleset of its own: the tests name the rule by its path in the ruleset.
	harnessRuleDir = "test-rules"
)

func runTestProject(projectModelArg string, opts testProjectOptions) {
	projectPath := log.AbsPathOrExit(projectModelArg, "project-model")
	nativeProjectPath := filepath.Join(projectPath, "project.yaml")

	if _, err := os.Stat(nativeProjectPath); err != nil {
		if os.IsNotExist(err) {
			out.Fatalf("No project model at `%s`", projectModelArg)
		}
		out.Fatal(fmt.Sprintf("Failed to access the project model `%s`", projectModelArg), err)
	}
	checkModelInputs(opts.dataflowModels)
	for _, ruleset := range opts.rulesets {
		if _, err := os.Stat(ruleset); os.IsNotExist(err) {
			out.Fatalf("Ruleset `%s` does not exist", ruleset)
		} else if err != nil {
			out.Fatal(fmt.Sprintf("Failed to access the ruleset `%s`", ruleset), err)
		}
	}

	maxMemory, err := utils.ParseMemoryValue(opts.maxMemory)
	if err != nil {
		out.FatalErr(fmt.Errorf("invalid --max-memory value `%s`: %w", opts.maxMemory, err))
	}
	if err := checkTimeout(opts.timeout); err != nil {
		out.FatalErr(err)
	}
	config, err := project.LoadConfig(projectPath)
	if err != nil {
		out.Fatal(fmt.Sprintf("Failed to read the project model `%s`", projectModelArg), err)
	}
	buildStatus := loadBuildStatus(projectPath)
	checkBuildStatus(buildStatus, "")
	lang, err := samplesLanguage(config, projectModelArg)
	if err != nil {
		out.Fatal(fmt.Sprintf("Failed to run the %s tests", opts.kind), err)
	}

	switch lang {
	case language.Java:
		// `opentaint compile` built the Java samples into the project model.
	case language.Go:
		requireGoToolchain()
		buildGoSamples(projectPath, config)
	default:
		failUnsupportedLanguage(lang)
	}

	outputDir := opts.outputDir
	if outputDir == "" {
		tmpDir, err := os.MkdirTemp("", "opentaint-test-"+string(opts.kind)+"s-*")
		if err != nil {
			out.Fatal("Failed to create a temporary directory", err)
		}
		outputDir = tmpDir
	} else {
		outputDir = log.AbsPathOrExit(outputDir, "output")
		if err := os.MkdirAll(outputDir, 0o755); err != nil {
			out.Fatal("Failed to create the output directory", err)
		}
	}

	ruleLoadReportPath := filepath.Join(outputDir, "rule-load-report.json")
	builder := NewAnalyzerBuilder().
		SetProject(nativeProjectPath).
		SetOutputDir(outputDir).
		SetSarifFileName(testSarifFile).
		SetSarifPaths(projectPath, true).
		SetIfdsAnalysisTimeout(int64(opts.timeout / time.Second)).
		SetRuleLoadReportPath(ruleLoadReportPath).
		EnableRunRuleTests()

	if opts.kind == ruleTests {
		rulesPath, err := utils.EnsureRulesPath(out)
		if err != nil {
			fail("Failed to prepare the built-in ruleset", err)
		}
		builder.AddRuleSet(rulesPath)
	}

	if maxMemory != "" {
		builder.SetMaxMemory(maxMemory)
	}

	for _, rs := range opts.rulesets {
		absPath := log.AbsPathOrExit(rs, "ruleset")
		builder.AddRuleSet(absPath)
	}

	if opts.kind == modelTests {
		ruleDir := filepath.Join(outputDir, harnessRuleDir)
		if err := os.MkdirAll(ruleDir, 0o755); err != nil {
			out.Fatal("Failed to write the harness rule", err)
		}
		if _, err := testmodel.WriteFixedRule(ruleDir, lang); err != nil {
			out.Fatal("Failed to write the harness rule", err)
		}
		builder.AddRuleSet(ruleDir)
	}

	for _, ruleID := range opts.ruleIDs {
		builder.AddRuleID(ruleID)
	}

	analyzerJarPath := requireAnalyzer()
	builder.SetJarPath(analyzerJarPath)

	addDataflowModels(builder, compileDataflowModels(opts.dataflowModels, analyzerJarPath))
	var passthroughReportPath string
	if len(opts.passthroughModels) > 0 {
		passthroughReportPath = filepath.Join(outputDir, "passthrough-load-report.json")
		addPassthroughModels(builder, opts.passthroughModels, passthroughReportPath)
	}

	builder.SetGoServerBinary(goServerBinary(config, buildStatus))
	javaRunner := requireAnalyzerJava()

	// Results left by an earlier run would pass for the results of this one.
	resultPath := filepath.Join(outputDir, testResultFile)
	sarifPath := filepath.Join(outputDir, testSarifFile)
	for _, path := range []string{resultPath, sarifPath, ruleLoadReportPath, passthroughReportPath} {
		if err := utils.RemoveIfExists(path); err != nil {
			fail("Failed to remove the old test results", err)
		}
	}

	if analyzerFail := runAnalyzer("Running "+string(opts.kind)+" tests", builder, javaRunner); analyzerFail != nil {
		out.FailureSuggestions(analyzerFailureSuggestions(analyzerFail, keepAnalyzerLog(builder.LogsFile(), outputDir), opts.timeout, opts.maxMemory)...)
		os.Exit(analyzerFail.ExitCode)
	}

	tr, err := analyzer.LoadTestResult(resultPath)
	if err != nil {
		fail("Failed to read the test results", err)
	}
	ruleLoadReport, err := loadreport.ReadRuleLoadReport(ruleLoadReportPath)
	if err != nil {
		fail("Failed to read the rule load report", err)
	}
	out.Blank()
	shownRuleLoadReportPath := ""
	if ruleLoadReport.HasProblems() {
		ruleLoadReport.Print(out)
		out.Blank()
		shownRuleLoadReportPath = ruleLoadReportPath
	}
	if report := readPassthroughLoadReport(passthroughReportPath); report != nil && report.HasProblems() {
		report.Print(out)
		out.Blank()
	}
	// The analyzer skips every sample when the rule loading stops the run.
	if len(ruleLoadReport.Errors) > 0 {
		loadreport.PrintErrors(out, ruleLoadReport.Errors)
		out.FailureSuggestions(stoppedRunSuggestions(ruleLoadReport, ruleLoadReportPath)...)
		os.Exit(1)
	}

	if tr.Failed() > 0 || len(tr.Skipped) > 0 {
		printTestResults(opts, tr, resultPath, shownRuleLoadReportPath)
		out.Blank()
	}
	if tr.Failed() == 0 && len(tr.Success) == 0 {
		out.Warnf("No %s tests ran", opts.kind)
		return
	}
	if tr.Failed() == 0 {
		out.Successf("%s", passedLine(opts.kind, len(tr.Success), len(tr.Skipped), len(tr.Disabled)))
		return
	}

	out.Printf("%s tests failed: %d of %d", opts.kind.title(), tr.Failed(), tr.Failed()+len(tr.Success))
	suggestions := withLogSuggestion()
	// The analyzer writes no SARIF report when no sample ran.
	if utils.PathExists(sarifPath) {
		userSarifPath := sarifPath
		if opts.outputDir != "" {
			userSarifPath = joinUserPath(opts.outputDir, testSarifFile)
		}
		suggestions = append(suggestions, output.Suggestion{
			Description: "To inspect the failing samples, run:",
			Command:     utils.NewSummaryCommand(userSarifPath).WithShowFindings().Build(),
		})
	}
	out.Suggestions(suggestions...)
	os.Exit(2)
}

// buildGoSamples tidies and builds the Go projects of a test project model, so that a sample that
// does not compile fails here and not in the analyzer log.
func buildGoSamples(projectModelPath string, config *project.Config) {
	err := out.RunWithSpinner("Building Go samples", func() error {
		for _, goProject := range config.GoProjects {
			dir := goProject.ProjectDir
			if !filepath.IsAbs(dir) {
				dir = filepath.Join(projectModelPath, dir)
			}
			if err := testproject.TidyGo(dir); err != nil {
				return err
			}
			if err := testproject.BuildGo(dir); err != nil {
				return err
			}
		}
		return nil
	})
	if err != nil {
		out.Fatal("Failed to build the samples", err)
	}
}

// samplesLanguage returns the language of the samples in the test project model at
// projectModelArg. The samples of a test project are in one language.
func samplesLanguage(config *project.Config, projectModelArg string) (language.Language, error) {
	hasJava, hasGo := len(config.JavaProjects) > 0, len(config.GoProjects) > 0
	switch {
	case hasJava && hasGo:
		return "", fmt.Errorf("`%s` has both Java and Go samples", projectModelArg)
	case hasJava:
		return language.Java, nil
	case hasGo:
		return language.Go, nil
	}
	return "", fmt.Errorf("`%s` has no samples", projectModelArg)
}

// printTestResults prints the number of passed tests, the failed and the skipped samples by
// category, and the outputs. ruleLoadReportPath is empty when the rule load report is not among
// them.
func printTestResults(opts testProjectOptions, tr *analyzer.TestResult, resultPath, ruleLoadReportPath string) {
	sb := out.Section(opts.kind.title()+" Test Results").
		Field("Passed", len(tr.Success))
	for _, category := range []struct {
		name    string
		samples []analyzer.TestSampleInfo
	}{
		{"False negatives", tr.FalseNegative},
		{"False positives", tr.FalsePositive},
	} {
		if len(category.samples) == 0 {
			continue
		}
		sb.Child(out.GroupItem(out.FieldItem(category.name, len(category.samples)), sampleItems(opts.kind, category.samples)...))
	}
	if len(tr.Skipped) > 0 {
		sb.Child(out.GroupItem(out.FieldItem("Skipped", len(tr.Skipped)), samplesByRule(tr.Skipped)...))
	}
	if len(tr.Disabled) > 0 {
		sb.Field("Disabled", len(tr.Disabled))
	}
	sb.Field("Results", resultPath)
	if ruleLoadReportPath != "" {
		sb.Field("Rule load report", ruleLoadReportPath)
	}
	sb.Render()
}

// sampleItems lists the failed samples: under their rule in rule tests, where one sample can pass
// for one rule and fail for another, and by name in model tests, which have one harness rule.
func sampleItems(kind testKind, samples []analyzer.TestSampleInfo) []any {
	if kind == ruleTests {
		return samplesByRule(samples)
	}
	names := make([]any, len(samples))
	for i, sample := range samples {
		names[i] = sample.Name
	}
	return names
}

// samplesByRule groups the samples under their rule, in the order in which the rules first
// appear. A sample is skipped when the analyzer loaded no rule or several rules with that ID.
func samplesByRule(samples []analyzer.TestSampleInfo) []any {
	var ruleIDs []string
	byRule := map[string][]any{}
	for _, sample := range samples {
		id := sample.RuleID
		if _, ok := byRule[id]; !ok {
			ruleIDs = append(ruleIDs, id)
		}
		byRule[id] = append(byRule[id], sample.Name)
	}
	groups := make([]any, len(ruleIDs))
	for i, id := range ruleIDs {
		groups[i] = out.GroupItem(id, byRule[id]...)
	}
	return groups
}

func passedLine(kind testKind, passed, skipped, disabled int) string {
	line := fmt.Sprintf("All %d %s tests passed", passed, kind)
	if passed == 1 {
		line = fmt.Sprintf("1 %s test passed", kind)
	}
	if skipped > 0 {
		line += fmt.Sprintf(", %d skipped", skipped)
	}
	if disabled > 0 {
		line += fmt.Sprintf(", %d disabled", disabled)
	}
	return line
}

// keepAnalyzerLog copies the analyzer log of a failed run into dir, next to the results, and
// returns the path of the copy. On an error it returns logsFile.
func keepAnalyzerLog(logsFile, dir string) string {
	if logsFile == "" {
		return ""
	}
	kept := filepath.Join(dir, filepath.Base(logsFile))
	if err := utils.CopyFile(logsFile, kept); err != nil {
		output.LogDebugf("Failed to copy the analyzer log to %s: %v", kept, err)
		return logsFile
	}
	return kept
}

func init() {
	testRuleCmd.AddCommand(testRuleRunCmd)

	testRuleRunCmd.Flags().StringArrayVar(&testRulesRuleset, "ruleset", nil, "Rules file or directory to load in addition to the built-in ruleset (repeatable)")
	addTestRunFlags(testRuleRunCmd, &testRulesOutputDir, &testRulesTimeout, &testRulesMaxMemory, &testRulesDataflow, &testRulesPassthrough)
	testRuleRunCmd.Flags().StringArrayVar(&testRulesRuleID, "rule-id", nil, "Run only the rule with this ID (repeatable)")
}
