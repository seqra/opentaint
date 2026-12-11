package sarif

import (
	"path/filepath"
	"testing"
)

func runAt(base string, results ...Result) Run {
	return Run{
		OriginalURIBaseIDS: map[string]ArtifactLocation{sourceRootBaseID: {URI: strptr(base)}},
		Results:            results,
	}
}

func primaryFile(t *testing.T, report *Report, runIdx int) string {
	t.Helper()
	base, err := report.projectPath(runIdx)
	if err != nil {
		t.Fatal(err)
	}
	return extractAbsolutePath(&report.Runs[runIdx].Results[0].Locations[0], base, "Result")
}

// Two projects of one scan each have a `main.go`. After the rebase the paths tell them apart, and
// each path still resolves to its own file.
func TestRebaseOnCommonDirTellsProjectsApart(t *testing.T) {
	root := t.TempDir()
	api := filepath.Join(root, "services", "api")
	gen := filepath.Join(root, "tools", "gen")
	step := makeStep(1, []string{"source"}, "main")
	step.Location.PhysicalLocation = &PhysicalLocation{ArtifactLocation: &ArtifactLocation{URI: strptr("main.go")}}
	report := &Report{Runs: []Run{
		runAt(api+string(filepath.Separator), makeFlowResult("r", Error, "main.go", 9, step)),
		runAt(gen, makeResult("r", Error, "main.go", 9, nil)),
		runAt(filepath.Join(root, "backend")),
	}}

	report.rebaseOnCommonDir()

	for runIdx, want := range []string{"services/api/main.go", "tools/gen/main.go"} {
		loc, _ := primaryNodeLoc(&report.Runs[runIdx].Results[0])
		if loc.relFilePath != want {
			t.Errorf("run %d: path = %q, want %q", runIdx, loc.relFilePath, want)
		}
	}
	if got, want := primaryFile(t, report, 0), filepath.Join(api, "main.go"); got != want {
		t.Errorf("file of run 0 = %q, want %q", got, want)
	}
	if got, want := primaryFile(t, report, 1), filepath.Join(gen, "main.go"); got != want {
		t.Errorf("file of run 1 = %q, want %q", got, want)
	}
	stepLoc := report.Runs[0].Results[0].CodeFlows[0].ThreadFlows[0].Locations[0].Location
	if got := stepLoc.extractNodeLoc().relFilePath; got != "services/api/main.go" {
		t.Errorf("code flow step path = %q, want services/api/main.go", got)
	}
	if got := findingFiles(report); got != 2 {
		t.Errorf("findingFiles() = %d, want 2", got)
	}
}

func TestRebaseOnCommonDirKeepsReportWithOneBase(t *testing.T) {
	root := t.TempDir()
	report := &Report{Runs: []Run{
		runAt(root, makeResult("r", Error, "src/App.java", 6, nil)),
		runAt(root, makeResult("r", Error, "lib/Util.java", 3, nil)),
	}}

	report.rebaseOnCommonDir()

	if loc, _ := primaryNodeLoc(&report.Runs[0].Results[0]); loc.relFilePath != "src/App.java" {
		t.Errorf("path = %q, want src/App.java", loc.relFilePath)
	}
	if base, _ := report.projectPath(1); base != root {
		t.Errorf("base = %q, want %q", base, root)
	}
}

// A path that is not relative to the base of its run names the file by itself.
func TestRebaseOnCommonDirKeepsAbsolutePath(t *testing.T) {
	root := t.TempDir()
	outside := filepath.Join(t.TempDir(), "gen.go")
	report := &Report{Runs: []Run{
		runAt(filepath.Join(root, "a"), makeResult("r", Error, outside, 1, nil)),
		runAt(filepath.Join(root, "b"), makeResult("r", Error, "main.go", 1, nil)),
	}}

	report.rebaseOnCommonDir()

	if got := *report.Runs[0].Results[0].Locations[0].PhysicalLocation.ArtifactLocation.URI; got != outside {
		t.Errorf("path = %q, want %q", got, outside)
	}
}
