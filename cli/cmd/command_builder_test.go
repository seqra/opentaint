package cmd

import (
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"testing"
)

func TestAppendVerbosityFlag(t *testing.T) {
	tests := []struct {
		name  string
		debug bool
		want  []string
	}{
		{name: "debug off emits info", debug: false, want: []string{"--verbosity=info"}},
		{name: "debug on emits debug", debug: true, want: []string{"--verbosity=debug"}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			b := &BaseCommandBuilder{debug: tt.debug}
			got := b.appendVerbosityFlag(nil)
			if !reflect.DeepEqual(got, tt.want) {
				t.Fatalf("appendVerbosityFlag(debug=%t) = %v, want %v", tt.debug, got, tt.want)
			}
		})
	}
}

func TestAppendVerbosityFlagPreservesExistingFlags(t *testing.T) {
	b := &BaseCommandBuilder{debug: true}
	got := b.appendVerbosityFlag([]string{"--project", "foo.yaml"})
	want := []string{"--project", "foo.yaml", "--verbosity=debug"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("appendVerbosityFlag did not preserve prior flags: got %v, want %v", got, want)
	}
}

func TestAnalyzerBuildNativeCommandRoutesGoModels(t *testing.T) {
	cmd := NewAnalyzerBuilder().
		SetProject("/project/project.yaml").
		SetOutputDir("/output").
		AddGoModel("/models/stdlib").
		BuildNativeCommand()

	if !containsFlagPair(cmd, "--go-models", "/models/stdlib") {
		t.Fatalf("Go model path not passed to analyzer; command was %v", cmd)
	}
}

// The analyzer reads the path of the Go server as a JVM property, so it goes before -jar.
func TestAnalyzerBuildNativeCommandPassesGoServer(t *testing.T) {
	cmd := NewAnalyzerBuilder().
		SetProject("/project/project.yaml").
		SetOutputDir("/output").
		SetGoServerBinary("/bin/go-ssa-server").
		BuildNativeCommand()

	property := slices.Index(cmd, "-Dgoir.server.binary=/bin/go-ssa-server")
	if property < 0 || property > slices.Index(cmd, "-jar") {
		t.Fatalf("Go server not passed as a JVM property; command was %v", cmd)
	}
}

// The analyzer log path is reported after an analyzer exception, so it must be the one the command writes.
func TestAnalyzerBuilderReportsItsLogsFile(t *testing.T) {
	b := NewAnalyzerBuilder().SetProject("/project/project.yaml").SetOutputDir("/output")
	cmd := b.BuildNativeCommand()
	t.Cleanup(func() { _ = os.RemoveAll(filepath.Dir(b.LogsFile())) })

	if filepath.Base(b.LogsFile()) != "analyzer.log" || !containsFlagPair(cmd, "--logs-file", b.LogsFile()) {
		t.Fatalf("LogsFile() = %q, command was %v", b.LogsFile(), cmd)
	}
}

// One model path can hold models of every language; each reaches the analyzer the way it loads them.
func TestAddDataflowModelsRoutesEachLanguage(t *testing.T) {
	root := t.TempDir()
	writeTestFile(t, filepath.Join(root, "java", "approximation.yaml"), "sourceProject: ..\n")
	writeTestFile(t, filepath.Join(root, "java", "classes", "opentaint", "Model.class"), "bytecode")
	writeTestFile(t, filepath.Join(root, "go", "go.mod"), "module opentaint\n")

	b := NewAnalyzerBuilder()
	addDataflowModels(b, compileDataflowModels([]string{root}, ""))

	if want := []string{filepath.Join(root, "java", "classes")}; !reflect.DeepEqual(b.dataflowApproximations, want) {
		t.Errorf("Java class directories = %v, want %v", b.dataflowApproximations, want)
	}
	if want := []string{filepath.Join(root, "go")}; !reflect.DeepEqual(b.goModels, want) {
		t.Errorf("Go model directories = %v, want %v", b.goModels, want)
	}
}

func writeTestFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
}

// containsFlagPair reports whether args contains the adjacent pair `flag value`.
func containsFlagPair(args []string, flag, value string) bool {
	for i := 0; i+1 < len(args); i++ {
		if args[i] == flag && args[i+1] == value {
			return true
		}
	}
	return false
}

// Dependencies must reach the autobuilder via its --dependency option so they land
// in project.yaml's dependencies field (resolvable library bytecode), distinct from
// --cp module classes. Folding them into --cp would misfile them as project classes.
func TestAutobuilderBuildNativeCommandRoutesDependenciesToDependencyFlag(t *testing.T) {
	cmd := NewAutobuilderBuilder().
		SetProjectRootDir("/src").
		SetProjectModel("/out").
		SetBuildType("cp").
		AddClasspath("/app.jar").
		AddDependency("/dep.jar").
		AddPackage("com.example").
		BuildNativeCommand()

	if !containsFlagPair(cmd, "--cp", "/app.jar") {
		t.Fatalf("classpath /app.jar not passed as --cp; command was %v", cmd)
	}
	if !containsFlagPair(cmd, "--dependency", "/dep.jar") {
		t.Fatalf("dependency /dep.jar not routed to --dependency; command was %v", cmd)
	}
	if containsFlagPair(cmd, "--cp", "/dep.jar") {
		t.Fatalf("dependency /dep.jar must not be folded into --cp; command was %v", cmd)
	}
	if !containsFlagPair(cmd, "--pkg", "com.example") {
		t.Fatalf("package com.example not passed as --pkg; command was %v", cmd)
	}
}

// The classes that the build produces must stay inside the project model: project.yaml refers to
// them, and the autobuilder otherwise puts them into a temporary directory.
func TestAutobuilderBuildNativeCommandKeepsBuildOutputInProjectModel(t *testing.T) {
	cmd := NewAutobuilderBuilder().
		SetProjectRootDir("/src").
		SetProjectModel("/out").
		BuildNativeCommand()

	for flag, value := range map[string]string{
		"--build":     "simple",
		"--result":    filepath.Join("/out", "project.yaml"),
		"--build-dir": filepath.Join("/out", "build"),
	} {
		if !containsFlagPair(cmd, flag, value) {
			t.Errorf("%s %s not passed; command was %v", flag, value, cmd)
		}
	}
}

func TestAnalyzerBuilderEmitsRuleIDIncludeAndExclude(t *testing.T) {
	cmd := NewAnalyzerBuilder().
		SetProject("p.yaml").
		AddRuleID("a.yaml:keep").
		AddRuleID("java.security.keep").
		AddRuleIDExclude("a.yaml:drop").
		AddRuleIDExclude("java.security.drop").
		BuildNativeCommand()

	for _, pair := range [][2]string{
		{"--semgrep-rule-id", "a.yaml:keep"},
		{"--semgrep-style-rule-id", "java.security.keep"},
		{"--semgrep-rule-id-exclude", "a.yaml:drop"},
		{"--semgrep-style-rule-id-exclude", "java.security.drop"},
	} {
		if !containsFlagPair(cmd, pair[0], pair[1]) {
			t.Errorf("missing %s %s: %v", pair[0], pair[1], cmd)
		}
	}
}

func TestAnalyzerBuilderExclusionOnlyEmitsNoInclusionFlags(t *testing.T) {
	cmd := NewAnalyzerBuilder().
		SetProject("p.yaml").
		AddRuleIDExclude("a.yaml:drop").
		BuildNativeCommand()

	for i, arg := range cmd {
		if arg == "--semgrep-rule-id" {
			t.Errorf("unexpected inclusion flag at %d: %v", i, cmd)
		}
	}
}
