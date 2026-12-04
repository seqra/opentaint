package project

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func TestLoadBuildStatus(t *testing.T) {
	dir := t.TempDir()
	if status, err := LoadBuildStatus(dir); status != nil || err != nil {
		t.Fatalf("model without status.json: %v, %v, want nil, nil", status, err)
	}

	content := `{"projects": [
  {"language": "java", "project": "/app/java", "errors": [{"toolchain": null, "causes": ["boom"]}]},
  {"language": "java", "project": "/app/lib", "errors": []},
  {"language": "go", "project": "/app/svc", "toolchain": "/usr/local/go"},
  {"language": "java", "project": "/app/cp", "toolchain": null}
]}`
	if err := os.WriteFile(filepath.Join(dir, "status.json"), []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
	status, err := LoadBuildStatus(dir)
	if err != nil {
		t.Fatalf("LoadBuildStatus: %v", err)
	}
	var failed []bool
	for _, p := range status.Projects {
		failed = append(failed, p.Failed())
	}
	if want := []bool{true, true, false, false}; !slices.Equal(failed, want) {
		t.Errorf("Failed() = %v, want %v", failed, want)
	}
	if !status.HasBuiltProject() {
		t.Error("HasBuiltProject() = false, want true")
	}
	if (&BuildStatus{Projects: status.Projects[:2]}).HasBuiltProject() {
		t.Error("HasBuiltProject() = true for failed projects only")
	}
	if !status.HasBuilt("go") || (&BuildStatus{Projects: status.Projects[:2]}).HasBuilt("java") {
		t.Error("HasBuilt() does not follow the built projects of the language")
	}
	if got := status.Projects[2].Toolchain; got != "/usr/local/go" {
		t.Errorf("Toolchain = %q, want /usr/local/go", got)
	}
}
