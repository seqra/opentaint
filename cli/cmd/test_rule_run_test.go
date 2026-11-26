package cmd

import (
	"fmt"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/utils/project"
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
	const sqli, xss = "java/security/sqli.yaml#sql-injection", "java/security/xss.yaml#xss"
	groups := samplesByRule([]analyzer.TestSampleInfo{
		{Name: "com.example.Xss#echo", RuleID: xss},
		{Name: "com.example.Sqli#concat", RuleID: sqli},
		{Name: "com.example.Xss#escaped", RuleID: xss},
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
	samples := []analyzer.TestSampleInfo{{Name: "com.example.Sqli#concat", RuleID: "java/security/sqli.yaml#sql-injection"}}
	if got := fmt.Sprint(sampleItems(ruleTests, samples)...); !strings.Contains(got, "java/security/sqli.yaml#sql-injection") {
		t.Errorf("rule tests: %q does not name the rule", got)
	}
	if got := fmt.Sprint(sampleItems(modelTests, samples)...); got != "com.example.Sqli#concat" {
		t.Errorf("model tests: got %q, want the sample alone", got)
	}
}

// The samples of a test project are in one language, and the harness rule is the one of that language.
func TestSamplesLanguage(t *testing.T) {
	java := []project.JavaProject{{SourceRoot: "java_0/sources"}}
	goProjects := []project.GoProject{{ProjectDir: "go_0"}}
	for _, tc := range []struct {
		name    string
		config  project.Config
		want    language.Language
		wantErr string
	}{
		{"java", project.Config{JavaProjects: java}, language.Java, ""},
		{"go", project.Config{GoProjects: goProjects}, language.Go, ""},
		{"both", project.Config{JavaProjects: java, GoProjects: goProjects}, "", "`model` has both Java and Go samples"},
		{"none", project.Config{}, "", "`model` has no samples"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := samplesLanguage(&tc.config, "model")
			if got != tc.want {
				t.Errorf("language = %q, want %q", got, tc.want)
			}
			if gotErr := errorText(err); gotErr != tc.wantErr {
				t.Errorf("error = %q, want %q", gotErr, tc.wantErr)
			}
		})
	}
}
