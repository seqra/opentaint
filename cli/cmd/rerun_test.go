package cmd

import (
	"os"
	"testing"
	"time"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/utils"
)

func withOSArgs(t *testing.T, args []string) {
	t.Helper()
	saved := os.Args
	os.Args = args
	t.Cleanup(func() { os.Args = saved })
}

func TestRerunWithoutDryRunStripsFlag(t *testing.T) {
	withOSArgs(t, []string{"/usr/bin/opentaint", "scan", "./proj", "--dry-run", "--color", "never"})
	got := rerun("dry-run")
	want := "opentaint scan ./proj --color never"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunWithoutDryRunStripsEqualsForm(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "compile", ".", "--dry-run=true", "-o", "./model"})
	got := rerun("dry-run")
	want := "opentaint compile . -o ./model"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunOmitsGithubToken(t *testing.T) {
	tests := []struct {
		args []string
		drop string
		want string
	}{
		{[]string{"--github-token", "secret", "scan", ".", "--dry-run"}, "dry-run", "opentaint scan ."},
		{[]string{"scan", ".", "--github-token=secret", "-t", "1m", "--quiet"}, "timeout", "opentaint scan . --quiet"},
		{[]string{"test", "approximation", "run", "model", "--github-token", "secret", "--max-memory=4G"}, "max-memory", "opentaint test model run model"},
	}
	for _, tt := range tests {
		withOSArgs(t, append([]string{"opentaint"}, tt.args...))
		if got := rerun(tt.drop); got != tt.want {
			t.Errorf("rerun(%q) = %q, want %q", tt.drop, got, tt.want)
		}
	}
}

func TestRerunWithoutDryRunQuotesSpaces(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "scan", "my project", "--dry-run"})
	got := rerun("dry-run")
	want := "opentaint scan 'my project'"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunReplacingFlagValueForm(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "scan", ".", "--max-memory", "8G"})
	got := rerun("max-memory", "--max-memory", "16G")
	want := "opentaint scan . --max-memory 16G"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunReplacingFlagAliasAndEqualsForm(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "scan", ".", "-t", "15m", "--timeout=10m"})
	got := rerun("timeout", "--timeout", "30m0s")
	want := "opentaint scan . --timeout 30m0s"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunReplacingFlagAppendsWhenAbsent(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "test", "rule", "run", "./model"})
	got := rerun("max-memory", "--max-memory", "16G")
	want := "opentaint test rule run ./model --max-memory 16G"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestRerunNamesARenamedCommandByItsNewPath(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "test", "approximation", "run", "./model", "--max-memory", "8G"})
	got := rerun("max-memory", "--max-memory", "16G")
	want := "opentaint test model run ./model --max-memory 16G"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}

func TestDoubledMemory(t *testing.T) {
	cases := map[string]string{
		"8G":    "16G",
		"12G":   "16G",
		"15G":   "16G",
		"1024m": "2048m",
		"0G":    "16G",
		"weird": "16G",
		"":      "16G",
	}
	for in, want := range cases {
		if got, ok := doubledMemory(in); !ok || got != want {
			t.Fatalf("doubledMemory(%q) = %q, %t, want %q", in, got, ok, want)
		}
	}
	if got, ok := doubledMemory("16384m"); ok {
		t.Fatalf("doubledMemory at the limit = %q, want none", got)
	}
}

func TestRetrySuggestion(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "scan", ".", "--max-memory", "8G"})

	oom, ok := retrySuggestion(analyzer.ExitOOM, 900e9, "8G")
	if !ok || oom.Description != "To retry with more memory, run:" || oom.Command != "opentaint scan . --max-memory 16G" {
		t.Fatalf("OOM retry = %+v ok=%t", oom, ok)
	}

	timeoutRetry, ok := retrySuggestion(analyzer.ExitTimeout, 10*time.Minute, "8G")
	if !ok || timeoutRetry.Description != "To retry with a longer timeout, run:" {
		t.Fatalf("timeout retry = %+v ok=%t", timeoutRetry, ok)
	}
	want := "opentaint scan . --max-memory 8G --timeout 15m"
	if timeoutRetry.Command != want {
		t.Fatalf("timeout retry command = %q, want %q", timeoutRetry.Command, want)
	}
	if retry, ok := retrySuggestion(analyzer.ExitTimeout, 15*time.Minute, "8G"); !ok || retry.Command != "" {
		t.Fatalf("timeout at cap retry = %+v ok=%t, want a suggestion with no command", retry, ok)
	}
	if _, ok := retrySuggestion(analyzer.ExitOOM, 15*time.Minute, "16G"); ok {
		t.Fatal("memory at cap must not produce a retry suggestion")
	}
	if retry, ok := retrySuggestion(analyzer.ExitTimeout, 10*time.Minute, "8G"); !ok || retry.Command != "opentaint scan . --max-memory 8G --timeout 15m" {
		t.Fatalf("timeout cap retry = %+v ok=%t", retry, ok)
	}

	if _, ok := retrySuggestion(analyzer.ExitException, 900e9, "8G"); ok {
		t.Fatal("exception exit code must not produce a retry suggestion")
	}
}

func TestShortDuration(t *testing.T) {
	for d, want := range map[time.Duration]string{
		4 * time.Minute:            "4m",
		90 * time.Second:           "1m30s",
		2 * time.Hour:              "2h",
		90 * time.Minute:           "1h30m",
		45 * time.Second:           "45s",
		time.Hour + 30*time.Second: "1h0m30s",
	} {
		if got := utils.ShortDuration(d); got != want {
			t.Errorf("ShortDuration(%v) = %q, want %q", d, got, want)
		}
	}
}

func TestJoinUserPathKeepsTheDotSlash(t *testing.T) {
	for base, want := range map[string]string{
		"./models":    "./models/src",
		"models":      "models/src",
		"/abs/models": "/abs/models/src",
		"../models":   "../models/src",
		"./a/../b":    "./b/src",
	} {
		if got := joinUserPath(base, "src"); got != want {
			t.Errorf("joinUserPath(%q) = %q, want %q", base, got, want)
		}
	}
}

func TestRerunNamesARenamedFlagByItsNewName(t *testing.T) {
	withOSArgs(t, []string{"opentaint", "scan", ".", "--dry-run", "--dataflow-approximations", "models", "--passthrough-approximations=pass.yaml"})
	got := rerun("dry-run")
	want := "opentaint scan . --dataflow-models models --passthrough-models=pass.yaml"
	if got != want {
		t.Fatalf("rerun() = %q, want %q", got, want)
	}
}
