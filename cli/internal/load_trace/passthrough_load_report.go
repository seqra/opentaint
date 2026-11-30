package load_trace

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"

	"github.com/seqra/opentaint/internal/output"
)

// PassThroughLoadReport is what the analyzer reported while it loaded the pass-through models:
// one entry for each file that it found under the given paths.
type PassThroughLoadReport struct {
	Files []PassThroughModelFile `json:"files"`
}

// PassThroughModelFile is a pass-through model file. The analyzer skips a file with an error.
type PassThroughModelFile struct {
	Path     string               `json:"path"`
	Language string               `json:"language,omitempty"`
	Models   int                  `json:"models"`
	Errors   []PassThroughProblem `json:"errors,omitempty"`
	Warnings []PassThroughProblem `json:"warnings,omitempty"`
}

// PassThroughProblem is an error or a warning about a pass-through model file.
type PassThroughProblem struct {
	Message string   `json:"message"`
	Causes  []string `json:"causes,omitempty"`
}

// passThroughFilesShown is how many files with problems the block lists.
const passThroughFilesShown = 5

func ReadPassThroughLoadReport(path string) (*PassThroughLoadReport, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var report PassThroughLoadReport
	if err := json.Unmarshal(data, &report); err != nil {
		return nil, fmt.Errorf("failed to parse `%s`: %w", path, err)
	}
	return &report, nil
}

// HasIssues reports whether a file has an error or a warning.
func (r *PassThroughLoadReport) HasIssues() bool {
	for _, file := range r.Files {
		if len(file.Errors) > 0 || len(file.Warnings) > 0 {
			return true
		}
	}
	return false
}

// Print prints the files with problems and the number of loaded models.
func (r *PassThroughLoadReport) Print(out *output.Printer) {
	var files []any
	for _, file := range r.Files {
		var items []any
		for _, problem := range file.Errors {
			items = append(items, out.ProblemItem(true, problem.Message, problem.Causes...))
		}
		for _, problem := range file.Warnings {
			items = append(items, out.ProblemItem(false, problem.Message, problem.Causes...))
		}
		if len(items) > 0 {
			files = append(files, out.GroupItem(file.Path, items...))
		}
	}
	out.Section("Pass-Through Models").
		Child(output.Truncated(files, passThroughFilesShown)...).
		Field("Total", r.total()).
		Render()
}

// total counts the loaded models, the files that the errors stopped, and the warnings.
func (r *PassThroughLoadReport) total() string {
	var models, skipped, warnings int
	for _, file := range r.Files {
		models += file.Models
		warnings += len(file.Warnings)
		if len(file.Errors) > 0 {
			skipped++
		}
	}
	parts := []string{output.Plural(models, "model") + " loaded"}
	if skipped > 0 {
		parts = append(parts, output.Plural(skipped, "file")+" skipped")
	}
	if warnings > 0 {
		parts = append(parts, output.Plural(warnings, "warning"))
	}
	return strings.Join(parts, ", ")
}
