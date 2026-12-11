package sarif

import (
	"path/filepath"
	"strings"
)

// sourceRootBaseID is the uriBaseId of the paths of a run.
const sourceRootBaseID = "%SRCROOT%"

// rebaseOnCommonDir makes the paths of a report with several projects relative to one directory.
//
// The analyzer writes a run for every project, with the directory of the project as the base of
// its paths. So two projects can each report `main.go`, and a path alone does not name a file.
// The directory that contains every base becomes the base of every run, and each path gets the
// rest of its old base in front: with the bases `/shop/backend` and `/shop/services/api`, the
// path `main.go` of the second run becomes `services/api/main.go` under `/shop`.
//
// A report whose runs share one base stays as it is.
func (report *Report) rebaseOnCommonDir() {
	bases := make(map[int]string)
	var dirs []string
	for runIdx := range report.Runs {
		base, ok := report.Runs[runIdx].OriginalURIBaseIDS[sourceRootBaseID]
		if !ok || base.URI == nil || !filepath.IsAbs(*base.URI) {
			continue
		}
		bases[runIdx] = filepath.Clean(*base.URI)
		dirs = append(dirs, bases[runIdx])
	}

	common := commonDir(dirs)
	if common == "" {
		return
	}

	for runIdx, dir := range bases {
		rel, err := filepath.Rel(common, dir)
		if err != nil || rel == "." {
			continue
		}

		run := &report.Runs[runIdx]
		prefix := filepath.ToSlash(rel) + "/"
		for resultIdx := range run.Results {
			run.Results[resultIdx].eachLocation(func(loc *Location) { loc.prefixPath(prefix) })
		}

		base := run.OriginalURIBaseIDS[sourceRootBaseID]
		base.URI = &common
		run.OriginalURIBaseIDS[sourceRootBaseID] = base
	}
}

// commonDir returns the deepest directory that contains every one of dirs, or "" when there is
// none, as for directories on different volumes.
func commonDir(dirs []string) string {
	if len(dirs) == 0 {
		return ""
	}

	common := dirs[0]
	for _, dir := range dirs[1:] {
		for !contains(common, dir) {
			parent := filepath.Dir(common)
			if parent == common {
				return ""
			}
			common = parent
		}
	}
	return common
}

func contains(dir, path string) bool {
	rel, err := filepath.Rel(dir, path)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

func (result *Result) eachLocation(visit func(*Location)) {
	for i := range result.Locations {
		visit(&result.Locations[i])
	}
	for i := range result.RelatedLocations {
		visit(&result.RelatedLocations[i])
	}
	for _, codeFlow := range result.CodeFlows {
		for _, threadFlow := range codeFlow.ThreadFlows {
			for _, step := range threadFlow.Locations {
				if step.Location != nil {
					visit(step.Location)
				}
			}
		}
	}
}

// prefixPath puts prefix in front of the path of the location. A path that is not relative to
// the base of its run, an absolute path or a URI with a scheme, stays as it is.
func (loc *Location) prefixPath(prefix string) {
	if loc.PhysicalLocation == nil || loc.PhysicalLocation.ArtifactLocation == nil {
		return
	}
	uri := loc.PhysicalLocation.ArtifactLocation.URI
	if uri == nil || *uri == "" || filepath.IsAbs(*uri) || strings.Contains(*uri, "://") {
		return
	}
	prefixed := prefix + *uri
	loc.PhysicalLocation.ArtifactLocation.URI = &prefixed
}
