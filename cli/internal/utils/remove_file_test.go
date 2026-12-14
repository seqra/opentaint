package utils

import (
	"errors"
	"os"
	"path/filepath"
	"testing"
)

func TestRemoveIfExists(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "report.sarif")
	if err := os.WriteFile(path, []byte("old report"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := RemoveIfExists(path); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(path); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected the report to be gone, stat returned %v", err)
	}
	if err := RemoveIfExists(path); err != nil {
		t.Fatalf("missing report: %v", err)
	}
	if err := RemoveIfExists(dir); err == nil {
		t.Error("expected an error for an empty directory")
	}
	if info, err := os.Stat(dir); err != nil || !info.IsDir() {
		t.Errorf("the directory should still exist, stat returned %v", err)
	}
}
