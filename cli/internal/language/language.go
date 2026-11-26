// Package language tells apart the Java and Go projects that the CLI creates: model projects and
// test projects.
package language

import (
	"fmt"
	"path/filepath"

	"github.com/seqra/opentaint/internal/utils"
)

// Language is a value of --language.
type Language string

const (
	Java Language = "java"
	Go   Language = "go"
)

// Name returns the name of the language in a sentence: Java or Go.
func (l Language) Name() string {
	switch l {
	case Java:
		return "Java"
	case Go:
		return "Go"
	}
	return string(l)
}

// The build files that the CLI writes at the root of a project.
const (
	GradleBuildFile = "build.gradle.kts"
	GoModuleFile    = "go.mod"
)

// DetectProject returns the language of the project at dir by its build file, or "" when dir
// holds none.
func DetectProject(dir string) (Language, error) {
	gradle := utils.IsFile(filepath.Join(dir, GradleBuildFile))
	goModule := utils.IsFile(filepath.Join(dir, GoModuleFile))
	switch {
	case gradle && goModule:
		return "", fmt.Errorf("`%s` holds both `%s` and `%s`", dir, GradleBuildFile, GoModuleFile)
	case gradle:
		return Java, nil
	case goModule:
		return Go, nil
	}
	return "", nil
}
