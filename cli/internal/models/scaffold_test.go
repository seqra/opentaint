package models

import (
	"archive/zip"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/testproject"
	"golang.org/x/mod/modfile"
)

func TestScaffoldGoCreatesModelModule(t *testing.T) {
	projectDir := filepath.Join(t.TempDir(), "models")
	dependencies := []string{
		"github.com/acme/library@v1.2.3",
		"example.com/other/v2@v2.0.1",
	}

	if err := ScaffoldGo(projectDir, dependencies); err != nil {
		t.Fatalf("ScaffoldGo: %v", err)
	}

	content, err := os.ReadFile(filepath.Join(projectDir, language.GoModuleFile))
	if err != nil {
		t.Fatal(err)
	}
	file, err := modfile.Parse(language.GoModuleFile, content, nil)
	if err != nil {
		t.Fatalf("generated go.mod is invalid: %v\n%s", err, content)
	}
	if file.Module == nil || file.Module.Mod.Path != "opentaint" {
		t.Fatalf("module path = %v, want opentaint", file.Module)
	}
	if file.Go == nil || file.Go.Version != testproject.GoVersion() {
		t.Fatalf("Go version = %v, want %s", file.Go, testproject.GoVersion())
	}

	gotDependencies := make([]string, 0, len(file.Require))
	for _, requirement := range file.Require {
		gotDependencies = append(gotDependencies, requirement.Mod.String())
	}
	wantDependenciesList := slices.Clone(dependencies)
	slices.Sort(wantDependenciesList)
	wantDependencies := strings.Join(wantDependenciesList, "\n")
	if strings.Join(gotDependencies, "\n") != wantDependencies {
		t.Fatalf("dependencies = %v, want %v", gotDependencies, dependencies)
	}
	if lang, err := language.DetectProject(projectDir); lang != language.Go || err != nil {
		t.Fatalf("DetectProject() = %q, %v, want go", lang, err)
	}
}

func TestScaffoldCreatesGradleModelProject(t *testing.T) {
	analyzerJar := filepath.Join(t.TempDir(), "analyzer.jar")
	writeAnalyzerJar(t, analyzerJar, []byte("api"))
	projectDir := filepath.Join(t.TempDir(), "models")

	if err := Scaffold(projectDir, nil, analyzerJar); err != nil {
		t.Fatalf("Scaffold: %v", err)
	}

	settings, err := os.ReadFile(filepath.Join(projectDir, "settings.gradle.kts"))
	if err != nil {
		t.Fatal(err)
	}
	if want := `rootProject.name = "dependency-models"`; !strings.Contains(string(settings), want) {
		t.Errorf("settings.gradle.kts does not contain %s:\n%s", want, settings)
	}
	if apiJar, err := os.ReadFile(apiJarPath(projectDir)); err != nil || string(apiJar) != "api" {
		t.Errorf("API jar = %q, %v, want the bundled jar", apiJar, err)
	}
	if lang, err := language.DetectProject(projectDir); lang != language.Java || err != nil {
		t.Fatalf("DetectProject() = %q, %v, want java", lang, err)
	}
}

func writeAnalyzerJar(t *testing.T, path string, apiJar []byte) {
	t.Helper()
	file, err := os.Create(path)
	if err != nil {
		t.Fatal(err)
	}
	writer := zip.NewWriter(file)
	entry, err := writer.Create(apiJarResourcePrefix + apiJarName)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := entry.Write(apiJar); err != nil {
		t.Fatal(err)
	}
	if err := writer.Close(); err != nil {
		t.Fatal(err)
	}
	if err := file.Close(); err != nil {
		t.Fatal(err)
	}
}

func TestGoModuleDoesNotWritePartialProject(t *testing.T) {
	projectDir := filepath.Join(t.TempDir(), "models")
	err := ScaffoldGo(projectDir, []string{"not-pinned"})
	if err == nil {
		t.Fatal("ScaffoldGo accepted an unpinned dependency")
	}
	if _, statErr := os.Stat(filepath.Join(projectDir, language.GoModuleFile)); !os.IsNotExist(statErr) {
		t.Fatalf("invalid scaffold wrote go.mod: %v", statErr)
	}
}

func TestScaffoldGoKeepsModelSourcesOnUpdate(t *testing.T) {
	projectDir := filepath.Join(t.TempDir(), "models")
	if err := ScaffoldGo(projectDir, nil); err != nil {
		t.Fatalf("first ScaffoldGo: %v", err)
	}
	modelPath := filepath.Join(projectDir, "net", "http", "model.go")
	writeFile(t, modelPath, "package http\n")

	if err := ScaffoldGo(projectDir, []string{"golang.org/x/text@v0.26.0"}); err != nil {
		t.Fatalf("second ScaffoldGo: %v", err)
	}
	content, err := os.ReadFile(modelPath)
	if err != nil {
		t.Fatalf("read model after update: %v", err)
	}
	if string(content) != "package http\n" {
		t.Fatalf("model changed on update: %q", content)
	}
}

func TestScaffoldGoKeepsGoModAfterInvalidUpdate(t *testing.T) {
	projectDir := filepath.Join(t.TempDir(), "models")
	if err := ScaffoldGo(projectDir, []string{"golang.org/x/text@v0.26.0"}); err != nil {
		t.Fatalf("first ScaffoldGo: %v", err)
	}
	goModPath := filepath.Join(projectDir, language.GoModuleFile)
	before, err := os.ReadFile(goModPath)
	if err != nil {
		t.Fatal(err)
	}

	if err := ScaffoldGo(projectDir, []string{"invalid"}); err == nil {
		t.Fatal("invalid update succeeded")
	}
	after, err := os.ReadFile(goModPath)
	if err != nil {
		t.Fatal(err)
	}
	if string(after) != string(before) {
		t.Fatal("invalid update changed go.mod")
	}
}
