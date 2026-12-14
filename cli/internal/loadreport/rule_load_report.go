package loadreport

import (
	"github.com/seqra/opentaint/internal/output"
)

// RuleLoadReport is what the analyzer reported while it loaded the rules: the problems of the rule
// selection, such as a rule ID that matches no rule, and the problems by rules file and rule. It
// has only the files and the rules with problems. An error of the rule selection, such as rule ID
// filters that leave no rule, stops the run: the analyzer skips the analysis.
type RuleLoadReport struct {
	Problems
	Files []RulesFile `json:"files,omitempty"`
}

type RulesFile struct {
	Path string `json:"path"`
	Problems
	Rules []Rule `json:"rules,omitempty"`
}

// Rule is a rule with problems. ID is the rule ID within its file.
type Rule struct {
	ID string `json:"id"`
	Problems
}

func ReadRuleLoadReport(path string) (*RuleLoadReport, error) {
	return readReport[RuleLoadReport](path)
}

// HasProblems reports whether the block of Print has a problem to show. The errors of the rule
// selection are not in the block.
func (r *RuleLoadReport) HasProblems() bool { return len(r.Warnings) > 0 || len(r.Files) > 0 }

// Print prints the problems in one block, or says that there are none. The errors of the rule
// selection are not in the block.
func (r *RuleLoadReport) Print(out *output.Printer) {
	items := Problems{Warnings: r.Warnings}.items(out, 1)
	for _, file := range r.Files {
		fileItems := file.items(out, 2)
		for _, rule := range file.Rules {
			fileItems = append(fileItems, out.GroupItem(rule.ID, rule.items(out, 3)...))
		}
		items = append(items, out.GroupItem(file.Path, fileItems...))
	}
	printLoadBlock(out, "Rule Loading", items, r.total())
}

// total counts the rules files and the rules that the errors stopped, and the warnings.
func (r *RuleLoadReport) total() string {
	warnings := len(r.Warnings)
	var skippedFiles, skippedRules int
	for _, file := range r.Files {
		if len(file.Errors) > 0 {
			skippedFiles++
		}
		warnings += len(file.Warnings)
		for _, rule := range file.Rules {
			if len(rule.Errors) > 0 {
				skippedRules++
			}
			warnings += len(rule.Warnings)
		}
	}
	return loadTotal(nil, []count{{skippedFiles, "file"}, {skippedRules, "rule"}}, warnings)
}
