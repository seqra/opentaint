package triage

import (
	"errors"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/sarif"
)

func result(ruleID string) sarif.Result {
	level := sarif.Error
	return sarif.Result{RuleID: &ruleID, Level: &level}
}
func report(results ...sarif.Result) *sarif.Report {
	return &sarif.Report{Runs: []sarif.Run{{Results: results}}}
}
func lvlptr(level sarif.Level) *sarif.Level { return &level }
func warn(ruleID string) sarif.Result {
	r := result(ruleID)
	r.Level = lvlptr(sarif.Warning)
	return r
}

func TestGateDisabledNeverTrips(t *testing.T) {
	rep := report(result("a"))
	count, tripped := Gate{}.Evaluate(rep)
	if tripped {
		t.Error("a disabled gate must never trip")
	}
	if count != 0 {
		t.Errorf("count: got %d, want 0", count)
	}
}

func TestGateCountsEveryFindingWithoutBaseline(t *testing.T) {
	rep := report(result("a"), warn("b"))
	count, tripped := Gate{Enabled: true}.Evaluate(rep)
	if !tripped || count != 2 {
		t.Errorf("got (%d, %v), want (2, true)", count, tripped)
	}
}

func TestGateRestrictsToSeverities(t *testing.T) {
	rep := report(result("a"), warn("b"))

	count, tripped := Gate{Enabled: true, Severities: []string{"error"}}.Evaluate(rep)
	if count != 1 || !tripped {
		t.Errorf("got (%d, %v), want (1, true)", count, tripped)
	}

	count, tripped = Gate{Enabled: true, Severities: []string{"note"}}.Evaluate(rep)
	if count != 0 || tripped {
		t.Errorf("got (%d, %v), want (0, false)", count, tripped)
	}
}

func TestParseGateSeverities(t *testing.T) {
	scanned := []string{"warning", "error"}
	if _, err := ParseGateSeverities([]string{"error", "warning"}, scanned); err != nil {
		t.Errorf("unexpected error: %v", err)
	}
	for _, value := range []string{"critical", "none"} {
		if _, err := ParseGateSeverities([]string{value}, scanned); err == nil {
			t.Errorf("expected an error for %s", value)
		}
	}
	_, err := ParseGateSeverities([]string{"note"}, scanned)
	if !errors.Is(err, errNotScanned) {
		t.Errorf("note outside --severity: error = %v, want %v", err, errNotScanned)
	}
	if _, err := ParseGateSeverities([]string{"note"}, []string{"note"}); err != nil {
		t.Errorf("note in --severity: unexpected error: %v", err)
	}
}

func TestParseGateSeveritiesKeepsTheValueAsWritten(t *testing.T) {
	scanned := []string{"warning", "error"}
	got, err := ParseGateSeverities([]string{" Error ", "warning"}, scanned)
	if err != nil || len(got) != 2 || got[0] != "error" || got[1] != "warning" {
		t.Errorf("ParseGateSeverities() = %v, %v, want [error warning]", got, err)
	}
	_, err = ParseGateSeverities([]string{"Bogus"}, scanned)
	if err == nil || !strings.Contains(err.Error(), "`Bogus`") {
		t.Errorf("error = %v, want the value as the user wrote it", err)
	}
	if _, err := ParseGateSeverities([]string{"error,warning"}, scanned); err == nil {
		t.Error("ParseGateSeverities accepted a comma-separated list")
	}
}
