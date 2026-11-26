package load_trace

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/seqra/opentaint/internal/output"
)

func TestRulesFilePath(t *testing.T) {
	root := t.TempDir()
	rulesDir := filepath.Join(root, "rules")
	rulesFile := filepath.Join(root, "single.yaml")
	if err := os.MkdirAll(filepath.Join(rulesDir, "java"), 0o755); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{filepath.Join(rulesDir, "java", "a.yaml"), rulesFile} {
		if err := os.WriteFile(path, []byte("rules: []\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rulesets := []string{rulesDir, rulesFile}

	if got, want := rulesFilePath("java/a.yaml", rulesets), filepath.Join(rulesDir, "java", "a.yaml"); got != want {
		t.Errorf("file in a ruleset directory: got %s, want %s", got, want)
	}
	if got := rulesFilePath("", rulesets); got != rulesFile {
		t.Errorf("ruleset that is a file: got %s, want %s", got, rulesFile)
	}
	if got := rulesFilePath("java/missing.yaml", rulesets); got != "java/missing.yaml" {
		t.Errorf("unknown file: got %s, want the name from the trace", got)
	}
}

func TestRulesFilePathKeepsAnAmbiguousName(t *testing.T) {
	root := t.TempDir()
	write := func(path string) string {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte("rules: []\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	fileA := write(filepath.Join(root, "a.yaml"))
	fileB := write(filepath.Join(root, "b.yaml"))
	builtin := filepath.Join(root, "builtin")
	write(filepath.Join(builtin, "go", "ssti.yaml"))
	custom := filepath.Join(root, "custom")
	write(filepath.Join(custom, "go", "ssti.yaml"))

	if got := rulesFilePath("go/ssti.yaml", []string{builtin, custom}); got != "go/ssti.yaml" {
		t.Errorf("one name in two rulesets: got %s, want the name from the trace", got)
	}
	if got, want := rulesFilePath("", []string{fileA, fileB}), fileA+" or "+fileB; got != want {
		t.Errorf("two single-file rulesets: got %s, want %s", got, want)
	}
}

func TestRuleLoadIssuesPrint(t *testing.T) {
	entry := func(message string, category Category, severity Severity) TraceEntry {
		return TraceEntry{Type: "Error", Message: message, Category: category, Severity: severity}
	}
	internalNote := entry("Skipped an unused pattern", CategoryInternalWarning, SeverityNonBlocking)
	trace := &SemgrepLoadTrace{FileTraces: []SemgrepFileLoadTrace{
		{Path: "broken.yaml", Entries: []TraceEntry{entry("Invalid YAML at line 3, column 14", CategoryRuleIssue, SeverityBlocking)}},
		{
			Path: "bad.yaml",
			Entries: []TraceEntry{
				entry("Ignored the unknown property `pattern-regex`", CategoryUnsupported, SeverityNonBlocking),
				{Type: "Info", Message: "Found 3 supported rules"},
			},
			RuleTraces: []*SemgrepRuleLoadTrace{
				{RuleId: "bad.yaml:syntax", RuleIdInFile: "syntax", Steps: []*SemgrepRuleLoadStepTrace{
					{Entries: []TraceEntry{entry("Invalid pattern", CategoryRuleIssue, SeverityBlocking), internalNote}},
				}},
				{RuleId: "bad.yaml:regex", RuleIdInFile: "regex", Entries: []TraceEntry{
					entry("Skipped the rule with no pattern", CategoryUnsupported, SeverityBlocking),
				}},
				{RuleId: "bad.yaml:good", RuleIdInFile: "good"},
			},
		},
		{Path: "clean.yaml", Entries: []TraceEntry{internalNote}},
	}}
	var buf bytes.Buffer
	out := output.NewWithWriter(&buf)
	_ = out.Configure("never", false)

	CollectRuleLoadIssues(trace, nil).Print(out)

	want := `╭─Rule Loading─╮
╰─┬────────────╯
  ├─ broken.yaml
  │  └─ Error: Invalid YAML at line 3, column 14
  ├─ bad.yaml
  │  ├─ Warning: Ignored the unknown property ` + "`pattern-regex`" + `
  │  ├─ syntax
  │  │  └─ Error: Invalid pattern
  │  └─ regex
  │     └─ Error: Skipped the rule with no pattern
  └─ Total: 1 file and 2 rules skipped, 1 warning
`
	if buf.String() != want {
		t.Errorf("Print() =\n%s\nwant\n%s", buf.String(), want)
	}
	if CollectRuleLoadIssues(&SemgrepLoadTrace{}, nil).HasProblems() {
		t.Error("an empty trace should have no issues")
	}
}

func TestCollectRuleLoadIssuesOfTheRuleset(t *testing.T) {
	unknownID := TraceEntry{Type: "Error", Message: "Rule ID 'typo' given to a rule filter matches no rule", Category: CategoryRuleIssue, Severity: SeverityNonBlocking}
	noRules := TraceEntry{Type: "Error", Message: "The rule filters leave no rule to run; the analysis is skipped", Category: CategoryRuleIssue, Severity: SeverityBlocking}

	issues := CollectRuleLoadIssues(&SemgrepLoadTrace{Entries: []TraceEntry{unknownID}}, nil)
	if !issues.HasProblems() || len(issues.RunErrors()) > 0 {
		t.Errorf("an unknown rule ID: HasProblems() = %v, RunErrors() = %q, want a warning", issues.HasProblems(), issues.RunErrors())
	}
	if CollectRuleLoadIssues(&SemgrepLoadTrace{Entries: []TraceEntry{noRules}}, nil).HasProblems() {
		t.Error("no rule left: HasProblems() = true, want false for a run error alone")
	}

	issues = CollectRuleLoadIssues(&SemgrepLoadTrace{Entries: []TraceEntry{unknownID, noRules}}, nil)
	if got := issues.RunErrors(); !slices.Equal(got, []string{noRules.Message}) {
		t.Errorf("no rule left: RunErrors() = %q, want %q", got, noRules.Message)
	}
	var buf bytes.Buffer
	out := output.NewWithWriter(&buf)
	_ = out.Configure("never", false)
	issues.Print(out)
	want := `╭─Rule Loading─╮
╰─┬────────────╯
  ├─ Warning: Rule ID 'typo' given to a rule filter matches no rule
  └─ Total: 1 warning
`
	if buf.String() != want {
		t.Errorf("Print() =\n%s\nwant\n%s", buf.String(), want)
	}
}
