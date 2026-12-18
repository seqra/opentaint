package cmd

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/utils/project"
	"github.com/spf13/viper"
)

// These tests cover only the --go-server-binary branch of ensureGoServerAvailable, which
// downloads nothing.

func TestEnsureGoServerAvailable_BinaryOverrideReturnsAbsPath(t *testing.T) {
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })

	dir := t.TempDir()
	bin := filepath.Join(dir, "go-ssa-server")
	if err := os.WriteFile(bin, []byte("#!/bin/sh\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	globals.Config.GoServer.Binary = bin

	got, err := ensureGoServerAvailable()
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !filepath.IsAbs(got) {
		t.Errorf("ensureGoServerAvailable() = %q, want an absolute path", got)
	}
	want, _ := filepath.Abs(bin)
	if got != want {
		t.Errorf("ensureGoServerAvailable() = %q, want %q", got, want)
	}
}

func TestEnsureGoServerAvailable_BinaryOverrideRelativePathResolvedToAbs(t *testing.T) {
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })

	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go-ssa-server"), []byte("x"), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)

	globals.Config.GoServer.Binary = "go-ssa-server" // relative to cwd

	got, err := ensureGoServerAvailable()
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !filepath.IsAbs(got) {
		t.Errorf("ensureGoServerAvailable() = %q, want absolute path from relative override", got)
	}
	if filepath.Base(got) != "go-ssa-server" {
		t.Errorf("ensureGoServerAvailable() basename = %q, want %q", filepath.Base(got), "go-ssa-server")
	}
}

func TestEnsureGoServerAvailable_BinaryOverrideMissingReturnsError(t *testing.T) {
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })

	globals.Config.GoServer.Binary = filepath.Join(t.TempDir(), "does-not-exist")

	got, err := ensureGoServerAvailable()
	if err == nil {
		t.Fatalf("expected error for non-existent override binary, got path %q", got)
	}
	if !strings.Contains(err.Error(), "does not exist") {
		t.Errorf("error should say that the binary does not exist, got: %v", err)
	}
}

func TestEnsureGoServerAvailable_BinaryOverrideDirectoryReturnsError(t *testing.T) {
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })

	// Point the override at a directory instead of an executable file.
	globals.Config.GoServer.Binary = t.TempDir()

	got, err := ensureGoServerAvailable()
	if err == nil {
		t.Fatalf("expected error when override points at a directory, got path %q", got)
	}
	if !strings.Contains(err.Error(), "directory") {
		t.Errorf("error should mention the path is a directory, got: %v", err)
	}
}

func TestEnsureGoServerAvailable_BinaryOverrideNotExecutable(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("windows has no executable bit")
	}
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })

	binary := filepath.Join(t.TempDir(), "go-ssa-server")
	if err := os.WriteFile(binary, []byte("#!/bin/sh\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	globals.Config.GoServer.Binary = binary

	_, err := ensureGoServerAvailable()
	var notExecutable notExecutableError
	if !errors.As(err, &notExecutable) || notExecutable.path != binary {
		t.Fatalf("error = %v, want notExecutableError for %s", err, binary)
	}
	if info, statErr := os.Stat(binary); statErr != nil || info.Mode()&0o111 != 0 {
		t.Errorf("the override was changed: %v, %v", info.Mode(), statErr)
	}
}

// The project model decides whether the analyzer needs go-ssa-server, whatever is on disk.
func TestGoServerBinaryWithoutGoProjects(t *testing.T) {
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })
	globals.Config.GoServer.Binary = filepath.Join(t.TempDir(), "does-not-exist")

	config := &project.Config{JavaProjects: []project.JavaProject{{SourceRoot: "java_0/sources"}}}
	if got := goServerBinary(config, nil); got != "" {
		t.Errorf("goServerBinary() = %q, want none for a model without Go projects", got)
	}

	// The model lists a Go project that failed to build, and the analyzer skips it.
	config.GoProjects = []project.GoProject{{ProjectDir: "go_0"}}
	status := &project.BuildStatus{Projects: []project.ProjectStatus{
		{Language: language.Java, Project: "/app"},
		{Language: language.Go, Project: "/app/svc", Errors: []project.BuildError{}},
	}}
	if got := goServerBinary(config, status); got != "" {
		t.Errorf("goServerBinary() = %q, want none for a model whose Go projects failed to build", got)
	}
}

func TestGoServerBinaryPointsAtTheGoServer(t *testing.T) {
	if _, err := exec.LookPath("go"); err != nil {
		t.Skip("no Go toolchain")
	}
	orig := globals.Config.GoServer.Binary
	t.Cleanup(func() { globals.Config.GoServer.Binary = orig })
	bin := filepath.Join(t.TempDir(), "go-ssa-server")
	if err := os.WriteFile(bin, []byte("#!/bin/sh\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	globals.Config.GoServer.Binary = bin

	config := &project.Config{GoProjects: []project.GoProject{{ProjectDir: "go_0"}}}
	if got := goServerBinary(config, nil); got != bin {
		t.Errorf("goServerBinary() = %q, want %q", got, bin)
	}
}

func TestScanSarifPaths(t *testing.T) {
	root := t.TempDir()
	model := prepareScanConfig(ScanConfig{ProjectModelPath: root}, nil)
	if model.UserProjectPath != root {
		t.Fatalf("scan root = %q, want model directory %q", model.UserProjectPath, root)
	}

	for _, tc := range []struct {
		name     string
		builder  *AnalyzerBuilder
		original bool
	}{
		{"model", NewAnalyzerBuilder(), false},
		{"sources", NewAnalyzerBuilder().UseOriginalSarifPaths(root), true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cmd := tc.builder.BuildNativeCommand()
			t.Cleanup(func() { _ = os.RemoveAll(filepath.Dir(tc.builder.LogsFile())) })
			if slices.Contains(cmd, "--sarif-use-original-paths") != tc.original ||
				slices.Contains(cmd, "--sarif-uri-base") != tc.original {
				t.Fatalf("unexpected SARIF path options: %v", cmd)
			}
			if tc.original && !containsFlagPair(cmd, "--sarif-uri-base", root+string(filepath.Separator)) {
				t.Fatalf("wrong SARIF base: %v", cmd)
			}
		})
	}
}

func TestRuleSelectionReadsFlagsEnvAndConfig(t *testing.T) {
	origRules := globals.Config.Rules
	t.Cleanup(func() {
		globals.Config.Rules = origRules
		globals.ConfigFile = ""
		viper.Reset()
		scanCmd.Flags().Lookup("rule-id").Changed = false
	})

	cfgFile := filepath.Join(t.TempDir(), "config.yaml")
	if err := os.WriteFile(cfgFile, []byte("rules:\n  only: [a.yaml:a]\n  exclude: [a.yaml:b]\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	globals.ConfigFile = cfgFile
	check := func(name string, only, exclude []string) {
		t.Helper()
		viper.Reset()
		initConfig(scanCmd)
		if !slices.Equal(globals.Config.Rules.Only, only) || !slices.Equal(globals.Config.Rules.Exclude, exclude) {
			t.Errorf("%s: only %v, exclude %v, want only %v, exclude %v", name, globals.Config.Rules.Only, globals.Config.Rules.Exclude, only, exclude)
		}
	}

	check("config", []string{"a.yaml:a"}, []string{"a.yaml:b"})

	t.Setenv("OPENTAINT_RULES_EXCLUDE", "java.c,java.d")
	check("env over config", []string{"a.yaml:a"}, []string{"java.c", "java.d"})

	if err := scanCmd.Flags().Set("rule-id", "x.yaml:x"); err != nil {
		t.Fatal(err)
	}
	check("--rule-id over config, the exclude kept", []string{"x.yaml:x"}, []string{"java.c", "java.d"})
}
