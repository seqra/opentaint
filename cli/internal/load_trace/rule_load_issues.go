package load_trace

import (
	"os"
	"path/filepath"
	"strings"

	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
)

// ruleLoadIssue is a problem with a rule, or with a whole rules file at the file level. A blocking
// problem stops the rule or the file, and a non-blocking one lets it load, possibly in part.
type ruleLoadIssue struct {
	blocking bool
	message  string
}

type ruleIssues struct {
	id     string
	issues []ruleLoadIssue
}

type fileIssues struct {
	path   string
	issues []ruleLoadIssue
	rules  []ruleIssues
}

// RuleLoadIssues is what the analyzer reported while it loaded the rules: about the whole ruleset,
// such as a rule ID filter that matches no rule, and by rules file and rule.
type RuleLoadIssues struct {
	issues []ruleLoadIssue
	files  []fileIssues
}

// HasProblems reports whether the block of Print has a problem to show. The errors of RunErrors
// are not in the block.
func (r RuleLoadIssues) HasProblems() bool { return len(r.files) > 0 || countWarnings(r.issues) > 0 }

// RunErrors returns the messages of the errors about the whole ruleset, such as rule ID filters
// that leave no rule. Such an error stops the run: the analyzer skips the analysis.
func (r RuleLoadIssues) RunErrors() []string {
	var messages []string
	for _, issue := range r.issues {
		if issue.blocking {
			messages = append(messages, issue.message)
		}
	}
	return messages
}

// CollectRuleLoadIssues picks the problems out of a rule load trace. The trace names a rules
// file relative to the ruleset that holds it, and rulesetPaths turn that name back into a path.
func CollectRuleLoadIssues(trace *SemgrepLoadTrace, rulesetPaths []string) RuleLoadIssues {
	result := RuleLoadIssues{issues: issuesIn(trace.Entries)}
	for _, fileTrace := range trace.FileTraces {
		file := fileIssues{
			path:   rulesFilePath(fileTrace.Path, rulesetPaths),
			issues: issuesIn(fileTrace.Entries),
		}
		for _, ruleTrace := range fileTrace.RuleTraces {
			if ruleTrace == nil {
				continue
			}
			rule := ruleIssues{id: ruleTrace.RuleIdInFile, issues: issuesIn(ruleTrace.Entries)}
			if rule.id == "" {
				rule.id = ruleTrace.RuleId
			}
			for _, step := range ruleTrace.Steps {
				if step != nil {
					rule.issues = append(rule.issues, issuesIn(step.Entries)...)
				}
			}
			if len(rule.issues) > 0 {
				file.rules = append(file.rules, rule)
			}
		}
		if len(file.issues) > 0 || len(file.rules) > 0 {
			result.files = append(result.files, file)
		}
	}
	return result
}

// rulesFilePath returns the path of a rules file that the trace names relative to its ruleset.
// A ruleset that is a single file has an empty name in the trace. The trace does not say which
// ruleset a name comes from, so a name found in several rulesets stays as the trace writes it.
func rulesFilePath(name string, rulesetPaths []string) string {
	var candidates []string
	for _, root := range rulesetPaths {
		info, err := os.Stat(root)
		if err != nil {
			continue
		}
		if !info.IsDir() {
			if name == "" {
				candidates = append(candidates, root)
			}
			continue
		}
		if name == "" {
			continue
		}
		if candidate := filepath.Join(root, filepath.FromSlash(name)); utils.IsFile(candidate) {
			candidates = append(candidates, candidate)
		}
	}
	switch {
	case len(candidates) == 1:
		return candidates[0]
	case name == "":
		return strings.Join(candidates, " or ")
	default:
		return name
	}
}

func issuesIn(entries []TraceEntry) []ruleLoadIssue {
	var issues []ruleLoadIssue
	for _, entry := range entries {
		if isProblem(entry) {
			issues = append(issues, ruleLoadIssue{blocking: entry.Severity == SeverityBlocking, message: entry.Message})
		}
	}
	return issues
}

// isProblem reports whether a trace entry is a problem to show. Info entries and the internal
// warnings that need no action are not.
func isProblem(entry TraceEntry) bool {
	switch entry.Category {
	case CategoryRuleIssue, CategoryUnsupported:
		return true
	case CategoryInternalWarning:
		return entry.Severity == SeverityBlocking
	}
	return false
}

// Print prints the problems in one block, or says that there are none. The errors of RunErrors
// are not in the block.
func (r RuleLoadIssues) Print(out *output.Printer) {
	var items []any
	for _, issue := range r.issues {
		if !issue.blocking {
			items = append(items, out.ProblemItem(false, issue.message))
		}
	}
	for _, file := range r.files {
		fileItems := issueItems(out, file.issues)
		for _, rule := range file.rules {
			fileItems = append(fileItems, out.GroupItem(rule.id, issueItems(out, rule.issues)...))
		}
		items = append(items, out.GroupItem(file.path, fileItems...))
	}
	printLoadBlock(out, "Rule Loading", items, r.total())
}

func issueItems(out *output.Printer, issues []ruleLoadIssue) []any {
	items := make([]any, 0, len(issues))
	for _, issue := range issues {
		items = append(items, out.ProblemItem(issue.blocking, issue.message))
	}
	return items
}

// total counts the rules files and the rules that the problems stopped, and the warnings.
func (r RuleLoadIssues) total() string {
	warnings := countWarnings(r.issues)
	var skippedFiles, skippedRules int
	for _, file := range r.files {
		if anyBlocking(file.issues) {
			skippedFiles++
		}
		warnings += countWarnings(file.issues)
		for _, rule := range file.rules {
			if anyBlocking(rule.issues) {
				skippedRules++
			}
			warnings += countWarnings(rule.issues)
		}
	}
	return loadTotal(nil, []count{{skippedFiles, "file"}, {skippedRules, "rule"}}, warnings)
}

func countWarnings(issues []ruleLoadIssue) int {
	n := 0
	for _, issue := range issues {
		if !issue.blocking {
			n++
		}
	}
	return n
}

func anyBlocking(issues []ruleLoadIssue) bool {
	for _, issue := range issues {
		if issue.blocking {
			return true
		}
	}
	return false
}
