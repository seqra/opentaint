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
	Path     string                 `json:"path"`
	Language string                 `json:"language,omitempty"`
	Models   int                    `json:"models"`
	Error    *PassThroughModelError `json:"error,omitempty"`
	Warnings []string               `json:"warnings,omitempty"`
}

// PassThroughModelError is the place of the error in the file where the YAML parser knows it.
type PassThroughModelError struct {
	Message string `json:"message"`
	Line    int    `json:"line,omitempty"`
	Column  int    `json:"column,omitempty"`
	Path    string `json:"path,omitempty"`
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
		if file.Error != nil || len(file.Warnings) > 0 {
			return true
		}
	}
	return false
}

// Print prints the files with problems and the number of loaded models.
func (r *PassThroughLoadReport) Print(out *output.Printer) {
	th := out.Theme()
	sb := out.Section("Pass-Through Models")
	var shown, hidden int
	for _, file := range r.Files {
		var items []any
		if file.Error != nil {
			items = append(items, th.Error.Render("Error:")+" "+file.Error.text())
		}
		for _, warning := range file.Warnings {
			items = append(items, th.Warning.Render("Warning:")+" "+warning)
		}
		switch {
		case len(items) == 0:
		case shown < passThroughFilesShown:
			sb.Group(file.Path, items...)
			shown++
		default:
			hidden++
		}
	}
	if hidden > 0 {
		sb.Text(fmt.Sprintf("... and %d more", hidden))
	}
	sb.Field("Total", r.total())
	sb.Render()
}

// total counts the loaded models, the files that the errors stopped, and the warnings.
func (r *PassThroughLoadReport) total() string {
	var models, skipped, warnings int
	for _, file := range r.Files {
		models += file.Models
		warnings += len(file.Warnings)
		if file.Error != nil {
			skipped++
		}
	}
	parts := []string{plural(models, "model") + " loaded"}
	if skipped > 0 {
		parts = append(parts, plural(skipped, "file")+" skipped")
	}
	if warnings > 0 {
		parts = append(parts, plural(warnings, "warning"))
	}
	return strings.Join(parts, ", ")
}

// text keeps the sentences of the message without the source excerpts and the positions that a
// YAML parser message repeats, and puts the place of the error after them.
func (e *PassThroughModelError) text() string {
	var sentences []string
	for _, line := range strings.Split(e.Message, "\n") {
		line = strings.TrimRight(line, " \t")
		// The excerpts, the carets under them and the positions are indented.
		if line == "" || strings.TrimLeft(line, " \t") != line {
			continue
		}
		sentences = append(sentences, line)
	}
	text := strings.Join(sentences, ": ")

	var place []string
	if e.Path != "" {
		place = append(place, e.Path)
	}
	if e.Line > 0 {
		place = append(place, fmt.Sprintf("line %d, column %d", e.Line, e.Column))
	}
	if len(place) > 0 {
		text += " (" + strings.Join(place, ", ") + ")"
	}
	return text
}
