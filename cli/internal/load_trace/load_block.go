package load_trace

import (
	"strings"

	"github.com/seqra/opentaint/internal/output"
)

// count is a number of things of one kind, such as 3 rules.
type count struct {
	n    int
	noun string
}

// printLoadBlock prints a block of load problems, or a line that says there are none, and the
// total.
func printLoadBlock(out *output.Printer, title string, items []any, total string) {
	sb := out.Section(title)
	if len(items) == 0 {
		sb.Text("No problems found")
	}
	sb.Child(items...)
	if total != "" {
		sb.Field("Total", total)
	}
	sb.Render()
}

// loadTotal says what loaded, what the errors skipped, and how many warnings there are, and leaves
// out a count of zero: `3 models loaded, 1 file skipped, 2 warnings`.
func loadTotal(loaded, skipped []count, warnings int) string {
	var parts []string
	if counts := joinCounts(loaded); counts != "" {
		parts = append(parts, counts+" loaded")
	}
	if counts := joinCounts(skipped); counts != "" {
		parts = append(parts, counts+" skipped")
	}
	if warnings > 0 {
		parts = append(parts, output.Plural(warnings, "warning"))
	}
	return strings.Join(parts, ", ")
}

func joinCounts(counts []count) string {
	var parts []string
	for _, c := range counts {
		if c.n > 0 {
			parts = append(parts, output.Plural(c.n, c.noun))
		}
	}
	return strings.Join(parts, " and ")
}
