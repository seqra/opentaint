package output

import (
	"fmt"
	"regexp"
	"strings"

	"charm.land/lipgloss/v2"
	"charm.land/lipgloss/v2/tree"
)

// ── Section ──────────────────────────────────────────────────────────
// A Section is a titled block of output rendered as a tree with a
// header box on top. It provides a fluent DSL for building structured
// CLI output.
//
// Usage:
//
//	out.Section("OpenTaint Scan").
//	    Field("Project", projectPath).
//	    Field("Output", outputPath).
//	    Group("Rules", "builtin", "custom.yaml").
//	    Render()

// SectionBuilder builds and renders a titled tree section.
type SectionBuilder struct {
	printer *Printer
	title   string
	items   []any // tree children: strings, *tree.Tree, or TreeItem
}

// Section starts building a new titled output section.
func (p *Printer) Section(title string) *SectionBuilder {
	return &SectionBuilder{
		printer: p,
		title:   title,
	}
}

// Field adds a "Key: Value" node to the section.
func (sb *SectionBuilder) Field(key string, value any) *SectionBuilder {
	sb.items = append(sb.items, sb.printer.FieldItem(key, value))
	return sb
}

func (sb *SectionBuilder) FieldNode(key string, value any) *SectionBuilder {
	th := sb.printer.theme
	root := th.FieldKey.Render(key)
	leaf := th.FieldValue.Render(fmt.Sprint(value))
	sb.items = append(sb.items, sb.printer.GroupItem(root, leaf))
	return sb
}

// FieldGroup adds a key with items under it.
func (sb *SectionBuilder) FieldGroup(key string, items ...any) *SectionBuilder {
	sb.items = append(sb.items, sb.printer.GroupItem(sb.printer.theme.FieldKey.Render(key), items...))
	return sb
}

// Text adds a plain text node.
func (sb *SectionBuilder) Text(text string) *SectionBuilder {
	sb.items = append(sb.items, text)
	return sb
}

// StyledText adds a text node rendered with a given style.
func (sb *SectionBuilder) StyledText(text string, style lipgloss.Style) *SectionBuilder {
	sb.items = append(sb.items, style.Render(text))
	return sb
}

// Line adds a blank line separator.
func (sb *SectionBuilder) Line() *SectionBuilder {
	sb.items = append(sb.items, "")
	return sb
}

// Group adds a named sub-tree with children.
func (sb *SectionBuilder) Group(name string, children ...any) *SectionBuilder {
	sb.items = append(sb.items, sb.printer.GroupItem(name, children...))
	return sb
}

// Child adds any tree node directly (string, *tree.Tree, etc).
func (sb *SectionBuilder) Child(children ...any) *SectionBuilder {
	sb.items = append(sb.items, children...)
	return sb
}

// GroupItem creates a named sub-tree with children and returns it
// for use as a nested child inside Group() or Child() calls.
func (p *Printer) GroupItem(name string, children ...any) *tree.Tree {
	th := p.theme
	sub := tree.Root(name).
		Enumerator(opentaintEnumerator).
		Indenter(opentaintIndenter).
		EnumeratorStyle(th.TreeBranch).
		IndenterStyle(th.TreeBranch).
		ItemStyle(th.TreeItem)
	for _, child := range children {
		sub.Child(child)
	}
	return sub
}

// Render builds and prints the section.
func (sb *SectionBuilder) Render() {
	p := sb.printer
	th := p.theme

	// Render header
	header := renderHeader(sb.title, th)
	fmt.Fprintln(p.w, header) //nolint:errcheck
	p.writeMirroredLine(header)

	// Build tree
	if len(sb.items) > 0 {
		body := indentTreeBlock(sb.buildTree(th).String())
		fmt.Fprintln(p.w, body) //nolint:errcheck
		p.writeMirroredLine(body)
	}
}

// String returns the rendered section as a string without printing.
func (sb *SectionBuilder) String() string {
	th := sb.printer.theme

	var buf strings.Builder

	header := renderHeader(sb.title, th)
	buf.WriteString(header)
	buf.WriteString("\n")

	if len(sb.items) > 0 {
		buf.WriteString(indentTreeBlock(sb.buildTree(th).String()))
	}

	return buf.String()
}

func opentaintEnumerator(children tree.Children, index int) string {
	isLast := index == children.Length()-1
	isSeparator := children.At(index).Value() == ""

	if isSeparator {
		if isLast {
			return "   "
		}
		return "│  "
	}

	if isLast {
		return "└─ "
	}
	return "├─ "
}

func opentaintIndenter(children tree.Children, index int) string {
	if index == children.Length()-1 {
		return "   "
	}
	return "│  "
}

func (sb *SectionBuilder) buildTree(th *Theme) *tree.Tree {
	t := tree.New().
		Enumerator(opentaintEnumerator).
		Indenter(opentaintIndenter).
		EnumeratorStyle(th.TreeBranch).
		IndenterStyle(th.TreeBranch).
		ItemStyle(th.TreeItem)

	for _, item := range sb.items {
		t.Child(item)
	}

	return t
}

// blockIndent indents the tree of a block under its header, and treeLevelWidth is the width of
// one level of the tree: `├─ ` or `│  `.
const (
	blockIndent    = "  "
	treeLevelWidth = 3
)

func indentTreeBlock(s string) string {
	if s == "" {
		return s
	}

	lines := strings.Split(s, "\n")
	for i := range lines {
		if lines[i] == "" {
			continue
		}
		// The tree pads the lines of a multi-line item to one width, and the padding would
		// wrap a narrow terminal.
		lines[i] = blockIndent + trimTrailingSpaces(lines[i])
	}

	return strings.Join(lines, "\n")
}

// trailingSpaces matches the spaces at the end of a line, before the color codes that may close
// it.
var trailingSpaces = regexp.MustCompile(`[ ]+((?:\x1b\[[0-9;]*m)*)$`)

// trimTrailingSpaces removes the spaces at the end of a line and keeps the color codes after them.
func trimTrailingSpaces(line string) string {
	return trailingSpaces.ReplaceAllString(line, "$1")
}

// ── Header rendering ─────────────────────────────────────────────────

func renderHeader(title string, th *Theme) string {
	titleLen := lipgloss.Width(title)
	boxWidth := titleLen + 4
	topLine := th.HeaderBorder.Render("╭─") +
		th.HeaderTitle.Render(title) +
		th.HeaderBorder.Render(strings.Repeat("─", max(boxWidth-titleLen-4, 0))+"─╮")

	bottomLine := th.HeaderBorder.Render("╰─┬" + strings.Repeat("─", max(boxWidth-4, 0)) + "╯")

	return topLine + "\n" + bottomLine
}

// ── Convenience helpers ──────────────────────────────────────────────

// FieldItem creates a "Key: Value" string for use inside Group() calls.
func (p *Printer) FieldItem(key string, value any) string {
	th := p.theme
	return th.FieldKey.Render(key+":") + " " + th.FieldValue.Render(fmt.Sprint(value))
}

// Plural returns n with noun, with an s after a number other than 1: "1 file", "3 files".
func Plural(n int, noun string) string {
	if n == 1 {
		return "1 " + noun
	}
	return fmt.Sprintf("%d %ss", n, noun)
}

// JoinOr joins the items as a list in a sentence: "a", "a or b", "a, b, or c".
func JoinOr(items []string) string {
	switch len(items) {
	case 0:
		return ""
	case 1:
		return items[0]
	case 2:
		return items[0] + " or " + items[1]
	}
	return strings.Join(items[:len(items)-1], ", ") + ", or " + items[len(items)-1]
}

// Truncated returns the first limit items and, for the rest, the item `... and N more`. A limit of
// 0 keeps every item, and so does one item past the limit: `... and 1 more` would take its line.
func Truncated(items []any, limit int) []any {
	if limit <= 0 || len(items) <= limit+1 {
		return items
	}
	return append(items[:limit:limit], fmt.Sprintf("... and %d more", len(items)-limit))
}

// ErrorLabel returns label, such as `Error:`, in the color of an error, for a problem inside a
// block.
func (p *Printer) ErrorLabel(label string) string {
	return p.theme.Error.Render(label)
}

func (p *Printer) WarningLabel(label string) string {
	return p.theme.Warning.Render(label)
}

// ProblemItem returns a problem inside a block: `Error: <message>`, or `Warning: <message>` when
// isError is false, with the causes under it, one on each line.
func (p *Printer) ProblemItem(isError bool, message string, causes ...string) string {
	label := p.WarningLabel("Warning:")
	if isError {
		label = p.ErrorLabel("Error:")
	}
	return strings.TrimSuffix(label+" "+message+"\n"+formatCauses(causes), "\n")
}

// ── Suggestion ───────────────────────────────────────────────────────

// Suggestion is one entry in a Suggestions block: a description and an
// optional command. When Command is empty the entry renders as plain text.
type Suggestion struct {
	Description string
	Command     string
}

// Suggestions prints a single "Suggestions" section containing every item.
// Items with a Command render the command as a styled child of the
// description; items without one render as plain styled text. Rendering
// nothing when there are no items keeps callers from emitting an empty block.
func (p *Printer) Suggestions(items ...Suggestion) {
	if len(items) == 0 {
		return
	}
	th := p.theme

	p.Blank()
	sb := p.Section("Suggestions")
	for _, item := range items {
		if item.Command == "" {
			sb.StyledText(item.Description, th.Suggestion)
		} else {
			sb.Child(p.GroupItem(th.Suggestion.Render(item.Description), th.Command.Render(item.Command)))
		}
	}
	sb.Render()
}

// FailureSuggestions prints the next steps of a failure where its error is, so that a user who
// redirects the output still sees them with the error.
func (p *Printer) FailureSuggestions(items ...Suggestion) {
	w := p.w
	p.w = p.errW
	defer func() { p.w = w }()
	p.Suggestions(items...)
}

// Suggest prints a single suggestion. Thin wrapper over Suggestions.
func (p *Printer) Suggest(description string, command string) {
	p.Suggestions(Suggestion{Description: description, Command: command})
}
