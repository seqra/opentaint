package loadreport

import (
	"fmt"
	"regexp"
	"strings"
	"unicode/utf8"

	"github.com/seqra/opentaint/internal/output"
)

// maxCauseLines is how many lines of the causes of one problem the output shows.
const maxCauseLines = 5

// maxExpectedTokens is how many tokens a syntax error of a pattern can name as expected and keep
// them. Where an expression may start, ANTLR names every token that can start one, about 60.
const maxExpectedTokens = 4

var (
	// syntaxErrorPosition is the position that the analyzer puts at the end of a syntax error of a
	// pattern, whose text is the one of ANTLR.
	syntaxErrorPosition = regexp.MustCompile(` at (?:column \d+|line \d+ of the pattern)$`)
	expectedTokens      = regexp.MustCompile(` expecting \{(?:'(?:[^'\\]|\\.)*'|[^'{}])*\}`)
	token               = regexp.MustCompile(`'(?:[^'\\]|\\.)*'|[^\s,'{}]+`)
)

// lines returns the lines under the message of p, each cut to width: the lines of its causes, at
// most maxCauseLines of them, and a hint when it is about an unknown name. The analyzer gives the
// text of another program, such as an exception, as it is.
func (p Problem) lines(width int) []string {
	var lines []any
	for _, cause := range p.Causes {
		for _, line := range strings.Split(cause, "\n") {
			if line = strings.TrimRight(line, "\r"); strings.TrimSpace(line) != "" {
				lines = append(lines, line)
			}
		}
	}
	lines = output.Truncated(lines, maxCauseLines)
	if p.UnknownName != nil {
		if hint := p.UnknownName.hint(); hint != "" {
			lines = append(lines, hint)
		}
	}
	result := make([]string, len(lines))
	for i, line := range lines {
		result[i] = cutLine(fmt.Sprint(line), width)
	}
	return result
}

// cutLine cuts line to width with … at the end. A syntax error of a pattern first loses a long set
// of expected tokens, and keeps its position at the end.
func cutLine(line string, width int) string {
	loc := syntaxErrorPosition.FindStringIndex(line)
	if loc == nil {
		return cut(line, width)
	}
	text, position := line[:loc[0]], line[loc[0]:]
	text = expectedTokens.ReplaceAllStringFunc(text, func(set string) string {
		if len(token.FindAllString(strings.TrimPrefix(set, " expecting "), -1)) > maxExpectedTokens {
			return ""
		}
		return set
	})
	return cut(text, width-utf8.RuneCountInString(position)) + position
}

func cut(text string, width int) string {
	if utf8.RuneCountInString(text) <= width {
		return text
	}
	return strings.TrimRight(string([]rune(text)[:max(width-1, 0)]), " ") + "…"
}
