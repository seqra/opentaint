package analyzer

import (
	"encoding/json"
	"fmt"
	"os"

	"github.com/seqra/opentaint/internal/language"
)

// TestSampleInfo is a test sample in test-result.json.
type TestSampleInfo struct {
	// Name is the function of a Go sample, and class#method of a Java sample, or the class alone
	// when the sample names no method.
	Name string
	// RuleID is the rule of the sample as rule-test.yaml names it: <rule-path>#<rule-id>, or the
	// rule path alone when the test names no rule in the file.
	RuleID string
}

// UnmarshalJSON decodes a sample in the form of its language. A Java sample has a class, a
// method, and a rule. A Go sample has a function and a rule ID in the form <rule-path>#<rule-id>.
func (s *TestSampleInfo) UnmarshalJSON(data []byte) error {
	var sample struct {
		Language language.Language `json:"language"`
	}
	if err := json.Unmarshal(data, &sample); err != nil {
		return err
	}
	switch sample.Language {
	case language.Java:
		var javaSample struct {
			ClassName  string `json:"className"`
			MethodName string `json:"methodName"`
			Rule       struct {
				RulePath string `json:"rulePath"`
				RuleID   string `json:"ruleId"`
			} `json:"rule"`
		}
		if err := json.Unmarshal(data, &javaSample); err != nil {
			return err
		}
		s.Name = javaSample.ClassName
		if javaSample.MethodName != "" {
			s.Name += "#" + javaSample.MethodName
		}
		s.RuleID = javaSample.Rule.RulePath
		if javaSample.Rule.RuleID != "" {
			s.RuleID += "#" + javaSample.Rule.RuleID
		}
	case language.Go:
		var goSample struct {
			Function string `json:"function"`
			RuleID   string `json:"ruleId"`
		}
		if err := json.Unmarshal(data, &goSample); err != nil {
			return err
		}
		s.Name = goSample.Function
		s.RuleID = goSample.RuleID
	default:
		return fmt.Errorf("a test sample has the unknown language `%s`", sample.Language)
	}
	return nil
}

type TestResult struct {
	Success       []TestSampleInfo `json:"success"`
	FalseNegative []TestSampleInfo `json:"falseNegative"`
	FalsePositive []TestSampleInfo `json:"falsePositive"`
	Skipped       []TestSampleInfo `json:"skipped"`
	Disabled      []TestSampleInfo `json:"disabled"`
}

// Failed is the number of samples with a wrong result. A skipped sample has no result: the
// analyzer loaded no rule for it, for example because the rule selection left the rule out.
func (tr *TestResult) Failed() int {
	return len(tr.FalseNegative) + len(tr.FalsePositive)
}

func LoadTestResult(path string) (*TestResult, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var tr TestResult
	if err := json.Unmarshal(data, &tr); err != nil {
		return nil, fmt.Errorf("parse %s: %w", path, err)
	}
	return &tr, nil
}
