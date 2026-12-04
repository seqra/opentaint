package loadreport

import (
	"os"
	"path/filepath"
	"time"
)

// timestampedPath returns <dir>/<prefix><time>.json and creates dir.
func timestampedPath(dir, prefix string) (string, error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return "", err
	}
	return filepath.Join(dir, prefix+time.Now().Format("2006-01-02_15-04-05")+".json"), nil
}

func RuleLoadReportPathIn(dir string) (string, error) {
	return timestampedPath(dir, "rule-load-report-")
}

func PassthroughLoadReportPathIn(dir string) (string, error) {
	return timestampedPath(dir, "passthrough-load-report-")
}
