package loadreport

import (
	"os"
	"path/filepath"

	"github.com/seqra/opentaint/internal/utils/log"
)

// timestampedPath returns <dir>/<prefix><time>.json and creates dir.
func timestampedPath(dir, prefix string) (string, error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return "", err
	}
	return filepath.Join(dir, prefix+log.Timestamp()+".json"), nil
}

func RuleLoadReportPathIn(dir string) (string, error) {
	return timestampedPath(dir, "rule-load-report-")
}

func PassthroughLoadReportPathIn(dir string) (string, error) {
	return timestampedPath(dir, "passthrough-load-report-")
}
