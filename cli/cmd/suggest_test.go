package cmd

import (
	"testing"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
)

func TestWithLogSuggestion(t *testing.T) {
	orig := globals.LogPath
	t.Cleanup(func() { globals.LogPath = orig })

	docker := output.Suggestion{Description: "docker hint", Command: "opentaint --docker"}

	globals.LogPath = "/tmp/run.log"
	got := withLogSuggestion(docker)
	if len(got) != 2 || got[0].Command != "/tmp/run.log" || got[1] != docker {
		t.Fatalf("with a log file: %+v, want the log file, then the docker hint", got)
	}

	globals.LogPath = ""
	if got := withLogSuggestion(docker); len(got) != 1 || got[0] != docker {
		t.Fatalf("without a log file: %+v, want only the docker hint", got)
	}
	if got := withLogSuggestion(); len(got) != 0 {
		t.Errorf("without a log file and hints: %+v, want none", got)
	}
}

func TestAnalyzerLogSuggestion(t *testing.T) {
	orig := globals.LogPath
	t.Cleanup(func() { globals.LogPath = orig })
	globals.LogPath = ""

	for code, want := range map[int]bool{analyzer.ExitException: true, analyzer.ExitOOM: false, analyzer.ExitTimeout: false, 1: false} {
		sug, ok := analyzerLogSuggestion(&analyzer.Error{ExitCode: code}, "/tmp/opentaint-1/analyzer.log")
		if ok != want {
			t.Errorf("exit %d: suggestion shown = %v, want %v", code, ok, want)
		}
		if ok && sug.Command != "/tmp/opentaint-1/analyzer.log" {
			t.Errorf("exit %d: command = %q, want the analyzer log", code, sug.Command)
		}
	}
	if _, ok := analyzerLogSuggestion(nil, "/tmp/analyzer.log"); ok {
		t.Error("a successful run points at the analyzer log")
	}

	globals.LogPath = "/tmp/run.log"
	if _, ok := analyzerLogSuggestion(&analyzer.Error{ExitCode: analyzer.ExitException}, "/tmp/analyzer.log"); ok {
		t.Error("a run with its own log file also points at the analyzer log")
	}
}
