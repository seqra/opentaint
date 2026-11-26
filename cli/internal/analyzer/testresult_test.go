package analyzer

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoadTestResult(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "test-result.json")
	content := `{
  "success": [{"className": "test.Ok", "methodName": "m", "rule": {"rulePath": "java/ok.yaml", "ruleId": "r1"}, "language": "java", "testSetName": "default"}],
  "falseNegative": [{"className": "test.Missed", "methodName": null, "rule": {"rulePath": "java/missed.yaml", "ruleId": null}, "language": "java", "testSetName": "default"}],
  "falsePositive": [],
  "skipped": [{"className": "test.NoRule", "methodName": "x", "rule": {"rulePath": "java/gone.yaml", "ruleId": "gone"}, "language": "java", "testSetName": "default"}],
  "disabled": []
}`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}

	tr, err := LoadTestResult(path)
	if err != nil {
		t.Fatalf("LoadTestResult: %v", err)
	}
	if want := (TestSampleInfo{Name: "test.Ok#m", RuleID: "java/ok.yaml#r1"}); len(tr.Success) != 1 || tr.Success[0] != want {
		t.Errorf("Success = %+v, want %+v", tr.Success, want)
	}
	if want := (TestSampleInfo{Name: "test.Missed", RuleID: "java/missed.yaml"}); tr.FalseNegative[0] != want {
		t.Errorf("FalseNegative = %+v, want %+v", tr.FalseNegative, want)
	}
	if got := tr.Failed(); got != 1 {
		t.Errorf("Failed() = %d, want 1: the falseNegative, and not the skipped sample", got)
	}
}

func TestLoadGoTestResult(t *testing.T) {
	path := filepath.Join(t.TempDir(), "test-result.json")
	content := `{
  "success": [],
  "falseNegative": [{"function": "test/security/cmdi.PositiveExec", "ruleId": "go/security/cmdi.yaml#command-injection", "language": "go", "testSetName": "default"}],
  "falsePositive": [], "skipped": [], "disabled": []
}`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}

	tr, err := LoadTestResult(path)
	if err != nil {
		t.Fatalf("LoadTestResult: %v", err)
	}
	want := TestSampleInfo{Name: "test/security/cmdi.PositiveExec", RuleID: "go/security/cmdi.yaml#command-injection"}
	if got := tr.FalseNegative[0]; got != want {
		t.Errorf("FalseNegative[0] = %+v, want %+v", got, want)
	}
}

// A sample is read by its language, and a language that the CLI does not know is an error.
func TestLoadTestResultUnknownLanguage(t *testing.T) {
	path := filepath.Join(t.TempDir(), "test-result.json")
	content := `{"success": [{"function": "test.F", "ruleId": "r.yaml#r", "language": "kotlin"}]}`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
	_, err := LoadTestResult(path)
	if err == nil || !strings.Contains(err.Error(), "unknown language `kotlin`") {
		t.Fatalf("error = %v, want the unknown language", err)
	}
}

func TestLoadTestResultMissingFile(t *testing.T) {
	if _, err := LoadTestResult(filepath.Join(t.TempDir(), "nope.json")); err == nil {
		t.Fatal("expected error for missing file")
	}
}
