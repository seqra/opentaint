package project

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"

	"github.com/seqra/opentaint/internal/language"
)

// BuildStatus is status.json, which the autobuilder writes next to project.yaml: every project
// that it found, and how its build went.
type BuildStatus struct {
	Projects []ProjectStatus `json:"projects"`
}

type ProjectStatus struct {
	Language language.Language `json:"language"`
	Project  string            `json:"project"`
	// Toolchain is the one that built the project. It may be empty for a project in the model.
	Toolchain string `json:"toolchain"`
	// Errors are the failed builds, one for each toolchain tried. A project that has the key, even
	// with an empty list, is not in the project model.
	Errors []BuildError `json:"errors"`
}

// Failed reports whether the project is not in the project model.
func (p ProjectStatus) Failed() bool {
	return p.Errors != nil
}

// HasBuiltProject reports whether a project is in the project model.
func (s *BuildStatus) HasBuiltProject() bool {
	return slices.ContainsFunc(s.Projects, func(p ProjectStatus) bool { return !p.Failed() })
}

// HasBuilt reports whether a project of the language is in the project model.
func (s *BuildStatus) HasBuilt(lang language.Language) bool {
	return slices.ContainsFunc(s.Projects, func(p ProjectStatus) bool { return p.Language == lang && !p.Failed() })
}

type BuildError struct {
	Toolchain string   `json:"toolchain"`
	Causes    []string `json:"causes"`
}

// LoadBuildStatus reads status.json of the project model. A model from an autobuilder that does
// not write it has none, and the result is nil.
func LoadBuildStatus(projectModelPath string) (*BuildStatus, error) {
	data, err := os.ReadFile(filepath.Join(projectModelPath, "status.json"))
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, fmt.Errorf("failed to read status.json: %w", err)
	}
	var status BuildStatus
	if err := json.Unmarshal(data, &status); err != nil {
		return nil, fmt.Errorf("failed to parse status.json: %w", err)
	}
	return &status, nil
}
