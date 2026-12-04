package loadreport

import (
	"strings"
	"unicode/utf8"

	"github.com/seqra/opentaint/internal/output"
)

// suggestionDistance is how many edits from the name a valid name that a hint suggests can be, as
// for a mistyped command in cobra.
const suggestionDistance = 2

// notClose is the distance of a valid name that a hint does not suggest.
const notClose = suggestionDistance + 1

// maxSuggestedNames is how many names a hint suggests. More names at the same distance do not
// tell which one is meant.
const maxSuggestedNames = 3

// maxListedNames is how many valid names a hint lists when none of them is close to the name.
const maxListedNames = 8

// hint returns a line for the cause of a problem about the name: the closest valid names, or all
// of them when none is close and there are few, or "" when there are many.
func (n UnknownName) hint() string {
	if closest := n.closest(); len(closest) > 0 {
		quoted := make([]string, len(closest))
		for i, name := range closest {
			quoted[i] = "`" + name + "`"
		}
		return "did you mean " + output.JoinOr(quoted) + "?"
	}
	if len(n.ValidNames) > 0 && len(n.ValidNames) <= maxListedNames {
		return "use " + output.JoinOr(n.ValidNames)
	}
	return ""
}

// closest returns the valid names at the smallest distance from the name, or none when no name
// is close or more than maxSuggestedNames are.
func (n UnknownName) closest() []string {
	if n.Name == "" {
		return nil
	}
	best := notClose
	var closest []string
	for _, valid := range n.ValidNames {
		switch d := distance(n.Name, valid); {
		case d < best:
			best, closest = d, []string{valid}
		case d == best && d < notClose:
			closest = append(closest, valid)
		}
	}
	if len(closest) > maxSuggestedNames {
		return nil
	}
	return closest
}

// distance is 0 when valid starts with name, case aside, and else the number of edits between
// them. A rule ID is also compared by its last part, so that a rule is found by that part alone
// and in another file.
func distance(name, valid string) int {
	name, valid = strings.ToLower(name), strings.ToLower(valid)
	if strings.HasPrefix(valid, name) {
		return 0
	}
	return min(edits(name, valid), edits(lastPart(name), lastPart(valid)))
}

// edits is the number of edits from name to valid, or notClose when they are more than
// suggestionDistance or than half of the name: a short name is a few edits from any other.
func edits(name, valid string) int {
	d := levenshtein(name, valid)
	if d > suggestionDistance || d > utf8.RuneCountInString(name)/2 {
		return notClose
	}
	return d
}

// lastPart returns the ID of a rule in its file: what follows the colon of a full rule ID, or the
// last dot of a Semgrep-style one. A name with neither is its own last part.
func lastPart(name string) string {
	if _, inFile, ok := strings.Cut(name, ":"); ok {
		return inFile
	}
	return name[strings.LastIndex(name, ".")+1:]
}

func levenshtein(a, b string) int {
	ar, br := []rune(a), []rune(b)
	prev := make([]int, len(br)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(ar); i++ {
		cur := make([]int, len(br)+1)
		cur[0] = i
		for j := 1; j <= len(br); j++ {
			cost := 1
			if ar[i-1] == br[j-1] {
				cost = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+cost)
		}
		prev = cur
	}
	return prev[len(br)]
}
