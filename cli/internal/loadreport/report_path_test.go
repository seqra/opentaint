package loadreport

import (
	"path/filepath"
	"testing"
	"time"
)

func TestLoadReportTimestamps(t *testing.T) {
	dir := t.TempDir()
	for prefix, makePath := range map[string]func(string) (string, error){
		"rule-load-report-":        RuleLoadReportPathIn,
		"passthrough-load-report-": PassthroughLoadReportPathIn,
	} {
		path, err := makePath(dir)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := time.Parse(prefix+"2006-01-02_15-04-05.000000.json", filepath.Base(path)); err != nil {
			t.Errorf("expected a report timestamp with microseconds: %v", err)
		}
	}
}
