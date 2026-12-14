package loadreport

import (
	"slices"
	"strings"
	"testing"
)

func TestProblemLines(t *testing.T) {
	expecting := "{'boolean', 'byte', 'char', 'new', 'this', 'void', DECIMAL_LITERAL, IDENTIFIER, METAVAR, '(', '<...'}"
	code := `'val session = sessionFactory.withOptions().tenantIdentifier(tenantResolver.currentTenant()).openSession()\nval'`
	for _, tc := range []struct {
		name    string
		problem Problem
		width   int
		want    []string
	}{
		{
			"a short cause stays",
			Problem{Causes: []string{"the alias is on the right of one condition"}}, 100,
			[]string{"the alias is on the right of one condition"},
		},
		{
			"a text of several lines gives a line for each, without the blank ones",
			Problem{Causes: []string{"first\n\n  second\n"}}, 100,
			[]string{"first", "  second"},
		},
		{
			"a line that ends with a carriage return loses it",
			Problem{Causes: []string{"first\r\n  second\r\n"}}, 100,
			[]string{"first", "  second"},
		},
		{
			"more lines than the limit end with a count",
			Problem{Causes: []string{"1\n2\n3", "4\n5\n6\n7"}}, 100,
			[]string{"1", "2", "3", "4", "5", "... and 2 more"},
		},
		{
			"a long line is cut",
			Problem{Causes: []string{strings.Repeat("word ", 30)}}, 20,
			[]string{"word word word word…"},
		},
		{
			"a syntax error loses a long set of expected tokens",
			Problem{Causes: []string{"mismatched input ')' expecting " + expecting + " at column 26"}}, 100,
			[]string{"mismatched input ')' at column 26"},
		},
		{
			"a syntax error keeps a short set of expected tokens, a brace among them",
			Problem{Causes: []string{"extraneous input ')' expecting {';', '}'} at line 2 of the pattern"}}, 100,
			[]string{"extraneous input ')' expecting {';', '}'} at line 2 of the pattern"},
		},
		{
			"a cut syntax error keeps its position",
			Problem{Causes: []string{"no viable alternative at input " + code + " at line 2 of the pattern"}}, 100,
			[]string{"no viable alternative at input 'val session = sessionFactory.withOptions()… at line 2 of the pattern"},
		},
		{
			"the hint follows the causes",
			Problem{Causes: []string{"a cause"}, UnknownName: &UnknownName{"cpoy", []string{"condition", "copy"}}}, 100,
			[]string{"a cause", "did you mean `copy`?"},
		},
	} {
		if got := tc.problem.lines(tc.width); !slices.Equal(got, tc.want) {
			t.Errorf("%s:\n got %q\nwant %q", tc.name, got, tc.want)
		}
	}
}
