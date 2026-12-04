package cmd

import (
	"fmt"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/analyzer"
)

func TestPassedLine(t *testing.T) {
	for _, tc := range []struct {
		kind                      testKind
		passed, skipped, disabled int
		want                      string
	}{
		{modelTests, 2, 0, 0, "All 2 model tests passed"},
		{ruleTests, 1, 0, 0, "1 rule test passed"},
		{ruleTests, 3, 0, 1, "All 3 rule tests passed, 1 disabled"},
		{ruleTests, 3, 2, 1, "All 3 rule tests passed, 2 skipped, 1 disabled"},
	} {
		if got := passedLine(tc.kind, tc.passed, tc.skipped, tc.disabled); got != tc.want {
			t.Errorf("passedLine(%q, %d, %d, %d) = %q, want %q", tc.kind, tc.passed, tc.skipped, tc.disabled, got, tc.want)
		}
	}
}

func TestSamplesByRule(t *testing.T) {
	sqli := analyzer.TestRuleInfo{RulePath: "java/security/sqli.yaml", RuleID: "sql-injection"}
	xss := analyzer.TestRuleInfo{RulePath: "java/security/xss.yaml", RuleID: "xss"}
	groups := samplesByRule([]analyzer.TestSampleInfo{
		{ClassName: "com.example.Xss", MethodName: "echo", Rule: xss},
		{ClassName: "com.example.Sqli", MethodName: "concat", Rule: sqli},
		{ClassName: "com.example.Xss", MethodName: "escaped", Rule: xss},
	})
	var got []string
	for _, group := range groups {
		got = append(got, fmt.Sprint(group))
	}
	text := strings.Join(got, "\n")
	for _, want := range []string{"java/security/xss.yaml#xss", "com.example.Xss#echo", "com.example.Xss#escaped", "java/security/sqli.yaml#sql-injection"} {
		if !strings.Contains(text, want) {
			t.Errorf("samplesByRule() has no %q:\n%s", want, text)
		}
	}
	if len(groups) != 2 || strings.Index(text, "xss.yaml") > strings.Index(text, "sqli.yaml") {
		t.Errorf("samplesByRule() = %d groups in the wrong order:\n%s", len(groups), text)
	}
}

func TestSampleItemsNameTheRuleOnlyInRuleTests(t *testing.T) {
	samples := []analyzer.TestSampleInfo{{
		ClassName: "com.example.Sqli", MethodName: "concat",
		Rule: analyzer.TestRuleInfo{RulePath: "java/security/sqli.yaml", RuleID: "sql-injection"},
	}}
	if got := fmt.Sprint(sampleItems(ruleTests, samples)...); !strings.Contains(got, "java/security/sqli.yaml#sql-injection") {
		t.Errorf("rule tests: %q does not name the rule", got)
	}
	if got := fmt.Sprint(sampleItems(modelTests, samples)...); got != "com.example.Sqli#concat" {
		t.Errorf("model tests: got %q, want the sample alone", got)
	}
}
