package language

import (
	"os"
	"path/filepath"
	"testing"
)

func TestDetectProject(t *testing.T) {
	both := projectDir(t, GradleBuildFile, GoModuleFile)
	for _, tc := range []struct {
		name    string
		dir     string
		want    Language
		wantErr string
	}{
		{"java", projectDir(t, GradleBuildFile), Java, ""},
		{"go", projectDir(t, GoModuleFile), Go, ""},
		{"neither", projectDir(t, "settings.gradle.kts"), "", ""},
		{"missing", filepath.Join(t.TempDir(), "missing"), "", ""},
		{"both", both, "", "`" + both + "` holds both `build.gradle.kts` and `go.mod`"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DetectProject(tc.dir)
			if got != tc.want {
				t.Errorf("language = %q, want %q", got, tc.want)
			}
			gotErr := ""
			if err != nil {
				gotErr = err.Error()
			}
			if gotErr != tc.wantErr {
				t.Errorf("error = %q, want %q", gotErr, tc.wantErr)
			}
		})
	}
}

func projectDir(t *testing.T, files ...string) string {
	t.Helper()
	dir := t.TempDir()
	for _, name := range files {
		if err := os.WriteFile(filepath.Join(dir, name), nil, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}
