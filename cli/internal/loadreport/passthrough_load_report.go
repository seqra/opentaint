package loadreport

import (
	"github.com/seqra/opentaint/internal/output"
)

// PassThroughLoadReport is what the analyzer reported while it loaded the pass-through models:
// one entry for each file that it found under the given paths.
type PassThroughLoadReport struct {
	Files []PassThroughModelFile `json:"files"`
}

// PassThroughModelFile is a pass-through model file. The analyzer skips a file with an error.
type PassThroughModelFile struct {
	Path     string `json:"path"`
	Language string `json:"language,omitempty"`
	Models   int    `json:"models"`
	Problems
}

func ReadPassThroughLoadReport(path string) (*PassThroughLoadReport, error) {
	return readReport[PassThroughLoadReport](path)
}

// HasProblems reports whether a file has an error or a warning.
func (r *PassThroughLoadReport) HasProblems() bool {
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
		if items := file.items(out, 2); len(items) > 0 {
			files = append(files, out.GroupItem(file.Path, items...))
		}
	}
	printLoadBlock(out, "Pass-Through Models", files, r.total())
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
	return loadTotal([]count{{models, "model"}}, []count{{skipped, "file"}}, warnings)
}
