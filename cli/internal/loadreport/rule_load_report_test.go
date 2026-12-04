package loadreport

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/seqra/opentaint/internal/output"
)

func readRuleLoadReport(t *testing.T, data string) *RuleLoadReport {
	t.Helper()
	path := filepath.Join(t.TempDir(), "rule-load-report.json")
	if err := os.WriteFile(path, []byte(data), 0o644); err != nil {
		t.Fatal(err)
	}
	report, err := ReadRuleLoadReport(path)
	if err != nil {
		t.Fatal(err)
	}
	return report
}

func printRuleLoadReport(report *RuleLoadReport) string {
	var buf bytes.Buffer
	out := output.NewWithWriter(&buf)
	_ = out.Configure("never", false)
	report.Print(out)
	return buf.String()
}

func TestRuleLoadReportPrint(t *testing.T) {
	report := readRuleLoadReport(t, `{
		"warnings": [{"message": "Found no rule with the rule ID `+"`java.nope`"+`"}],
		"files": [
			{"path": "/r/java/join.yaml", "rules": [
				{"id": "join-chain", "errors": [{"message": "Unsupported chain of `+"`on`"+` conditions through the alias `+"`m`"+`", "causes": ["the alias is on the right of one condition and on the left of another"]}]}
			]},
			{
				"path": "/r/java/search.yaml",
				"warnings": [{"message": "Ignored the unknown property `+"`pattern-whatever`"+` at line 146, column 9"}],
				"rules": [
					{"id": "unsupported-mode", "errors": [{"message": "Unsupported mode `+"`extract`"+`, use search, taint, or join"}]},
					{"id": "duplicate", "warnings": [{"message": "Skipped a second rule with the rule ID `+"`java/search.yaml:duplicate`"+`"}]}
				]
			},
			{"path": "/r/java/syntax.yaml", "errors": [{"message": "Invalid YAML at line 4, column 12", "causes": ["expected ',' or ']', but got :"]}]}
		]
	}`)

	want := `╭─Rule Loading─╮
╰─┬────────────╯
  ├─ Warning: Found no rule with the rule ID ` + "`java.nope`" + `
  ├─ /r/java/join.yaml
  │  └─ join-chain
  │     └─ Error: Unsupported chain of ` + "`on`" + ` conditions through the alias ` + "`m`" + `
  │          the alias is on the right of one condition and on the left of another
  ├─ /r/java/search.yaml
  │  ├─ Warning: Ignored the unknown property ` + "`pattern-whatever`" + ` at line 146, column 9
  │  ├─ unsupported-mode
  │  │  └─ Error: Unsupported mode ` + "`extract`" + `, use search, taint, or join
  │  └─ duplicate
  │     └─ Warning: Skipped a second rule with the rule ID ` + "`java/search.yaml:duplicate`" + `
  ├─ /r/java/syntax.yaml
  │  └─ Error: Invalid YAML at line 4, column 12
  │       expected ',' or ']', but got :
  └─ Total: 1 file and 2 rules skipped, 3 warnings
`
	if got := printRuleLoadReport(report); got != want {
		t.Errorf("Print() =\n%s\nwant\n%s", got, want)
	}
	if !report.HasProblems() || len(report.Errors) > 0 {
		t.Errorf("HasProblems() = %v, Errors = %v, want problems and no run error", report.HasProblems(), report.Errors)
	}
}

func TestRuleLoadReportNoRuleLeft(t *testing.T) {
	report := readRuleLoadReport(t, `{
		"errors": [{"message": "No rule is left to run"}],
		"warnings": [{"message": "Found no rule with the rule ID `+"`java/flow.yaml:nope`"+`"}]
	}`)

	want := `╭─Rule Loading─╮
╰─┬────────────╯
  ├─ Warning: Found no rule with the rule ID ` + "`java/flow.yaml:nope`" + `
  └─ Total: 1 warning
`
	if got := printRuleLoadReport(report); got != want {
		t.Errorf("Print() =\n%s\nwant\n%s", got, want)
	}
	if len(report.Errors) != 1 {
		t.Errorf("Errors = %v, want the error of the rule selection", report.Errors)
	}
	report.Warnings = nil
	if report.HasProblems() {
		t.Error("HasProblems() = true for a run error alone, want false")
	}
}

func TestRuleLoadReportClean(t *testing.T) {
	report := readRuleLoadReport(t, `{}`)

	want := `╭─Rule Loading─╮
╰─┬────────────╯
  └─ No problems found
`
	if got := printRuleLoadReport(report); got != want {
		t.Errorf("Print() =\n%s\nwant\n%s", got, want)
	}
	if report.HasProblems() {
		t.Error("HasProblems() = true, want false")
	}
}

func TestReadRuleLoadReportFails(t *testing.T) {
	dir := t.TempDir()
	if _, err := ReadRuleLoadReport(filepath.Join(dir, "missing.json")); err == nil {
		t.Error("a missing report: want an error")
	}
	broken := filepath.Join(dir, "broken.json")
	if err := os.WriteFile(broken, []byte("{"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := ReadRuleLoadReport(broken); err == nil {
		t.Error("a broken report: want an error")
	}
}

func TestRuleLoadReportPrintCutsCausesToTheLine(t *testing.T) {
	long := Problem{Message: "Failed to load the rule", Causes: []string{strings.Repeat("word ", 60)}}
	report := &RuleLoadReport{
		Problems: Problems{Warnings: []Problem{long}},
		Files: []RulesFile{{
			Path:     "/r/java/a.yaml",
			Problems: Problems{Errors: []Problem{long}},
			Rules:    []Rule{{ID: "a", Problems: Problems{Errors: []Problem{long}}}},
		}},
	}
	var cut int
	for _, line := range strings.Split(printRuleLoadReport(report), "\n") {
		width := utf8.RuneCountInString(line)
		if width > 160 {
			t.Errorf("line of %d characters: %q", width, line)
		}
		if strings.HasSuffix(line, "…") {
			cut++
			if width < 155 {
				t.Errorf("cut to %d characters, not to the line: %q", width, line)
			}
		}
	}
	if cut != 3 {
		t.Errorf("cut %d causes, want 3", cut)
	}
}
