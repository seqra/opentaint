package validation

import (
	"os"
	"path/filepath"
)

// ValidateSourceDir checks that projectRoot, the sources to compile, is a directory.
func ValidateSourceDir(projectRoot string) error {
	return requireDirExists(projectRoot, "project directory")
}

// IsProjectModel returns true if absProjectRoot contains a project.yaml file,
// indicating it is a compiled project model rather than a source directory.
func IsProjectModel(absProjectRoot string) bool {
	_, err := os.Stat(filepath.Join(absProjectRoot, "project.yaml"))
	return err == nil
}
