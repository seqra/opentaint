package loadreport

import (
	"bytes"
	"encoding/json"
	"testing"

	"github.com/seqra/opentaint/internal/output"
)

func TestPassThroughLoadReportPrint(t *testing.T) {
	data := `{"files": [
		{"path": "/m/a.yaml", "language": "java", "models": 3},
		{"path": "/m/b.yaml", "language": "java", "models": 1, "warnings": [{"message": "Ignored the section ` + "`sink`" + `"}]},
		{"path": "/m/c.yaml", "models": 0, "errors": [{"message": "Invalid YAML at line 3, column 3", "causes": ["expected the node content, but found '-'"]}]},
		{"path": "/m/d.yaml", "language": "go", "models": 0}
	]}`
	var report PassThroughLoadReport
	if err := json.Unmarshal([]byte(data), &report); err != nil {
		t.Fatal(err)
	}
	var buf bytes.Buffer
	out := output.NewWithWriter(&buf)
	_ = out.Configure("never", false)

	report.Print(out)

	want := `╭─Pass-Through Models─╮
╰─┬───────────────────╯
  ├─ /m/b.yaml
  │  └─ Warning: Ignored the section ` + "`sink`" + `
  ├─ /m/c.yaml
  │  └─ Error: Invalid YAML at line 3, column 3
  │       expected the node content, but found '-'
  └─ Total: 4 models loaded, 1 file skipped, 1 warning
`
	if buf.String() != want {
		t.Errorf("Print() =\n%s\nwant\n%s", buf.String(), want)
	}
	if !report.HasProblems() {
		t.Error("HasProblems() = false, want true")
	}
	if clean := (&PassThroughLoadReport{Files: report.Files[:1]}); clean.HasProblems() {
		t.Error("HasProblems() = true for a clean report")
	}

	buf.Reset()
	(&PassThroughLoadReport{Files: report.Files[3:]}).Print(out)
	want = `╭─Pass-Through Models─╮
╰─┬───────────────────╯
  └─ No problems found
`
	if buf.String() != want {
		t.Errorf("Print() of no models and no problems =\n%s\nwant\n%s", buf.String(), want)
	}
}
