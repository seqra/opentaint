package loadreport

import (
	"encoding/json"
	"fmt"
	"os"

	"github.com/seqra/opentaint/internal/output"
)

// Problem is an error or a warning in a load report of the analyzer.
type Problem struct {
	Message     string       `json:"message"`
	Causes      []string     `json:"causes,omitempty"`
	UnknownName *UnknownName `json:"unknownName,omitempty"`
}

// UnknownName is a name that is not valid in its place, with all the names that are, sorted.
type UnknownName struct {
	Name       string   `json:"name"`
	ValidNames []string `json:"validNames"`
}

// Problems are the errors and the warnings about one part of a load report. An error stops that
// part.
type Problems struct {
	Errors   []Problem `json:"errors,omitempty"`
	Warnings []Problem `json:"warnings,omitempty"`
}

// items returns the problems as the items of a block at depth in its tree, 1 for the items of the
// block itself.
func (p Problems) items(out *output.Printer, depth int) []any {
	width := out.CauseWidth(depth)
	items := make([]any, 0, len(p.Errors)+len(p.Warnings))
	for _, problem := range p.Errors {
		items = append(items, out.ProblemItem(true, problem.Message, problem.lines(width)...))
	}
	for _, problem := range p.Warnings {
		items = append(items, out.ProblemItem(false, problem.Message, problem.lines(width)...))
	}
	return items
}

// PrintErrors prints the problems as the errors of the command, each with its causes under it.
func PrintErrors(out *output.Printer, problems []Problem) {
	for _, problem := range problems {
		out.ErrorDetails(problem.Message, problem.lines(out.CauseWidth(0))...)
	}
}

func readReport[T any](path string) (*T, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var report T
	if err := json.Unmarshal(data, &report); err != nil {
		return nil, fmt.Errorf("failed to parse `%s`: %w", path, err)
	}
	return &report, nil
}
