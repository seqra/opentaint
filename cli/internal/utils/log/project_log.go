package log

import (
	"path/filepath"
	"time"
)

// Timestamp includes microseconds so scans started in the same second can have
// separate logs and load reports.
func Timestamp() string {
	return time.Now().Format("2006-01-02_15-04-05.000000")
}

// OpenProjectLog opens a timestamped log file directly inside logDir and swaps
// the global SwitchableWriter to write to it. Returns the log file path.
func OpenProjectLog(logDir string) (string, error) {
	logPath := filepath.Join(logDir, Timestamp()+".log")
	if _, err := OpenLogFileAt(logPath); err != nil {
		return "", err
	}
	return logPath, nil
}
