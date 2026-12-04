package cmd

import (
	"bytes"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils/project"
)

func TestBuildErrorLines(t *testing.T) {
	got := buildErrorLines([]project.BuildError{
		{Toolchain: "/jdk/17", Causes: []string{"a", "b\nc", "d", "e", "f", "g"}},
		{Toolchain: "/jdk/21", Causes: []string{"a", "b", "c", "d", "e", "f"}},
		{Causes: []string{"`go env GOROOT` failed"}},
	})
	want := []string{
		"toolchain `/jdk/17`:",
		"  a", "  b", "  c", "  d", "  e",
		"  ... and 2 more",
		"toolchain `/jdk/21`:",
		"  a", "  b", "  c", "  d", "  e", "  f",
		"`go env GOROOT` failed",
	}
	if !slices.Equal(got, want) {
		t.Errorf("buildErrorLines() = %q, want %q", got, want)
	}
}

func TestRelativeProjectPath(t *testing.T) {
	root := t.TempDir()
	for _, tc := range []struct{ root, path, want string }{
		{root, filepath.Join(root, "app", "java"), filepath.Join(root, "app", "java")},
		{root, root, root},
		{root, "/elsewhere/app", "/elsewhere/app"},
		{"", filepath.Join(root, "app"), filepath.Join(root, "app")},
	} {
		if got := relativeProjectPath(tc.root, tc.path); got != tc.want {
			t.Errorf("relativeProjectPath(%q, %q) = %q, want %q", tc.root, tc.path, got, tc.want)
		}
	}
	t.Chdir(root)
	if got := relativeProjectPath("./", filepath.Join(root, "app")); got != "./app" {
		t.Errorf("relativeProjectPath(./, app) = %q, want ./app", got)
	}
}

// A project that failed to build is a warning while another project is left to analyze.
func TestCheckBuildStatusWarnsAboutSkippedProjects(t *testing.T) {
	var buf bytes.Buffer
	orig := out
	out = output.NewWithWriter(&buf)
	t.Cleanup(func() { out = orig })

	root := t.TempDir()
	t.Chdir(root)
	checkBuildStatus(&project.BuildStatus{Projects: []project.ProjectStatus{
		{Language: "java", Project: filepath.Join(root, "java"), Errors: []project.BuildError{{Toolchain: "/jdk/17", Causes: []string{"compile failed"}}}},
		{Language: "go", Project: filepath.Join(root, "go"), Toolchain: "/usr/local/go"},
	}}, ".")

	want := "Warning: Skipped the Java project at `java`\n  toolchain `/jdk/17`:\n    compile failed\n"
	if got := buf.String(); !strings.Contains(got, want) || strings.Contains(got, "Go project") {
		t.Errorf("output = %q, want it to contain %q and nothing about the Go project", got, want)
	}

	buf.Reset()
	checkBuildStatus(&project.BuildStatus{Projects: []project.ProjectStatus{{Language: "go", Project: root}}}, ".")
	checkBuildStatus(nil, ".")
	if buf.Len() != 0 {
		t.Errorf("output = %q, want none when every project is built or there is no status", buf.String())
	}
}
