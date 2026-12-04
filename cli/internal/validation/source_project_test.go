package validation

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestValidateSourceDir(t *testing.T) {
	file := filepath.Join(t.TempDir(), "somefile.txt")
	if err := os.WriteFile(file, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	for path, want := range map[string]string{
		"/nonexistent/path/to/project": "does not exist",
		file:                           "is not a directory",
	} {
		if err := ValidateSourceDir(path); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("ValidateSourceDir(%q) = %v, want an error with %q", path, err, want)
		}
	}
	if err := ValidateSourceDir(t.TempDir()); err != nil {
		t.Errorf("ValidateSourceDir(empty dir) = %v, want nil", err)
	}
}

func TestIsProjectModel(t *testing.T) {
	dir := t.TempDir()
	if IsProjectModel(dir) {
		t.Error("IsProjectModel(dir without project.yaml) = true")
	}
	if err := os.WriteFile(filepath.Join(dir, "project.yaml"), nil, 0o644); err != nil {
		t.Fatal(err)
	}
	if !IsProjectModel(dir) {
		t.Error("IsProjectModel(dir with project.yaml) = false")
	}
}
