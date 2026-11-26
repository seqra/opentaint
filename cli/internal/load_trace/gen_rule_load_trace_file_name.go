package load_trace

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

func RuleLoadTracePathIn(dir string) (string, error) {
	return timestampedPath(dir, "rule-load-trace-")
}

func PassthroughLoadReportPathIn(dir string) (string, error) {
	return timestampedPath(dir, "passthrough-load-report-")
}
