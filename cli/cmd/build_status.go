package cmd

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils/project"
)

// maxBuildCauseLines is how many lines of the causes of one failed build a message shows.
const maxBuildCauseLines = 5

// loadBuildStatus reads the build status of the project model. A status that does not load is
// logged and left unchecked, as for a model without one.
func loadBuildStatus(absProjectModelPath string) *project.BuildStatus {
	status, err := project.LoadBuildStatus(absProjectModelPath)
	if err != nil {
		output.LogInfof("Build status of %s is not checked: %v", absProjectModelPath, err)
	}
	return status
}

// errNoBuiltProject is the error of a build whose status has no project to analyze.
var errNoBuiltProject = errors.New("the build produced no project to analyze")

// checkBuildStatus warns about the projects of a project model that this run did not compile that
// failed to build, and fails when no project is left to analyze. A nil status is not checked.
func checkBuildStatus(status *project.BuildStatus, projectRoot string) {
	if status == nil || status.HasBuiltProject() {
		warnSkippedProjects(status, projectRoot)
		return
	}
	out.Blank()
	failBuildStatus(status, projectRoot)
}

// warnSkippedProjects warns about the projects that the autobuilder failed to build.
func warnSkippedProjects(status *project.BuildStatus, projectRoot string) {
	if status == nil {
		return
	}
	blank := true
	for _, p := range status.Projects {
		if !p.Failed() {
			continue
		}
		if blank {
			out.Blank()
			blank = false
		}
		out.Warn("Skipped the "+describeProject(p, projectRoot), buildErrorLines(p.Errors)...)
	}
}

// failBuildStatus prints the projects of a build status with no project to analyze as errors, and
// exits with code 1.
func failBuildStatus(status *project.BuildStatus, projectRoot string) {
	if len(status.Projects) == 0 {
		where := "the project model"
		if projectRoot != "" {
			where = fmt.Sprintf("`%s`", projectRoot)
		}
		out.Errorf("Found no project in %s", where)
	}
	for _, p := range status.Projects {
		out.ErrorDetails("Failed to build the "+describeProject(p, projectRoot), buildErrorLines(p.Errors)...)
	}
	out.Suggestions(withLogSuggestion()...)
	os.Exit(1)
}

// describeProject names a project of the build status in a message: "Java project at `app`". The
// path is relative to projectRoot, the project root as the user wrote it, which is "" for a
// project model that the user gave.
func describeProject(p project.ProjectStatus, projectRoot string) string {
	return fmt.Sprintf("%s project at `%s`", p.Language.Name(), relativeProjectPath(projectRoot, p.Project))
}

// relativeProjectPath returns the path of a project in the build status relative to the project root
// as the user wrote it. A path outside of the root, or with no root, stays as it is.
func relativeProjectPath(projectRoot, absPath string) string {
	if projectRoot == "" {
		return absPath
	}
	absRoot, err := filepath.Abs(projectRoot)
	if err != nil {
		return absPath
	}
	rel, err := filepath.Rel(absRoot, absPath)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return absPath
	}
	return joinUserPath(projectRoot, rel)
}

// buildErrorLines returns the lines under the message about a project that failed to build: for
// each build, its toolchain and the first lines of its causes.
func buildErrorLines(errors []project.BuildError) []string {
	var lines []string
	for _, e := range errors {
		indent := ""
		if e.Toolchain != "" {
			lines = append(lines, fmt.Sprintf("toolchain `%s`:", e.Toolchain))
			indent = "  "
		}
		var causes []any
		for _, cause := range e.Causes {
			for _, line := range strings.Split(cause, "\n") {
				causes = append(causes, line)
			}
		}
		for _, line := range output.Truncated(causes, maxBuildCauseLines) {
			lines = append(lines, indent+fmt.Sprint(line))
		}
	}
	return lines
}
