package loadreport

import (
	"strings"

	"github.com/seqra/opentaint/internal/output"
)

// suggestionDistance is how many edits from the name a valid name that a hint suggests can be, as
// for a mistyped command in cobra.
const suggestionDistance = 2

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

// closest returns the valid names at the smallest distance from the name when it is at most
// suggestionDistance.
func (n UnknownName) closest() []string {
	best := suggestionDistance + 1
	var closest []string
	for _, valid := range n.ValidNames {
		switch d := distance(n.Name, valid); {
		case d < best:
			best, closest = d, []string{valid}
		case d == best:
			closest = append(closest, valid)
		}
	}
	return closest
}

// distance is the number of edits from name to valid, case aside, and 0 when valid starts with
// name. A rule ID is also compared by the ID of the rule in its file, the part after the colon, so
// that a rule in another file is found too.
func distance(name, valid string) int {
	name, valid = strings.ToLower(name), strings.ToLower(valid)
	if strings.HasPrefix(valid, name) {
		return 0
	}
	d := levenshtein(name, valid)
	_, nameInFile, nameOK := strings.Cut(name, ":")
	_, validInFile, validOK := strings.Cut(valid, ":")
	if nameOK && validOK {
		d = min(d, levenshtein(nameInFile, validInFile))
	}
	return d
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
