package globals

import (
	"runtime"
	"strings"
)

// ArtifactDef declaratively describes a downloadable artifact.
type ArtifactDef struct {
	Name        string // human-readable name ("Autobuilder", "Analyzer", "Rules")
	RepoName    string // GitHub repository name
	AssetName   string // GitHub release asset filename
	LibSubpath  string // path relative to lib/ directory
	CachePrefix string // cache filename prefix ("analyzer_")
	CacheSuffix string // cache filename suffix (".jar", "")
	BindVersion string // compile-time bind version
	Version     string // user-configured version
	Override    string
	Unpack      bool // unpack tar.gz; also implies dir-based cache entry
}

// CacheName returns the cache filename/dirname for this artifact version.
func (a ArtifactDef) CacheName() string {
	return a.CachePrefix + a.Version + a.CacheSuffix
}

// Kind returns the lowercase artifact kind (e.g. "autobuilder").
func (a ArtifactDef) Kind() string {
	return strings.ToLower(a.Name)
}

const BuiltinRulesetLabel = "Built-in ruleset"

// Label is the name of the artifact in the output. Name is not used there because Kind and the
// cache paths derive from it.
func (a ArtifactDef) Label() string {
	switch a.Kind() {
	case "rules":
		return BuiltinRulesetLabel
	case "goserver":
		return "Go server"
	}
	return a.Name
}

// Noun is the name of the artifact inside a sentence: "analyzer", "rules", "Go server".
func (a ArtifactDef) Noun() string {
	if a.Kind() == "goserver" {
		return a.Label()
	}
	return a.Kind()
}

// TagPrefix is the release tag prefix of the artifact, such as "analyzer/". The go-ssa-server
// tags start with "go-server/", not with its kind.
func (a ArtifactDef) TagPrefix() string {
	if a.Kind() == "goserver" {
		return "go-server/"
	}
	return a.Kind() + "/"
}

// IsBindVersion reports whether the configured version matches the compile-time bind version.
func (a ArtifactDef) IsBindVersion() bool {
	return a.Version == a.BindVersion
}

// WithVersion returns a copy of the ArtifactDef with Version overridden.
func (a ArtifactDef) WithVersion(v string) ArtifactDef {
	a.Version = v
	return a
}

// Artifacts returns the list of artifact definitions, reading current globals and Config.
// This is a function (not a var) so it picks up mutable bind version vars and Config at call time.
func Artifacts() []ArtifactDef {
	// The cached go-ssa-server keeps .exe on windows, so that it stays executable there.
	goServerCacheSuffix := ""
	if runtime.GOOS == "windows" {
		goServerCacheSuffix = ".exe"
	}
	return []ArtifactDef{
		{
			Name:        "Autobuilder",
			RepoName:    Config.Repo,
			AssetName:   AutobuilderAssetName,
			LibSubpath:  AutobuilderAssetName,
			CachePrefix: "autobuilder_",
			CacheSuffix: ".jar",
			BindVersion: AutobuilderBindVersion,
			Version:     Config.Autobuilder.Version,
			Override:    Config.Autobuilder.JarPath,
		},
		{
			Name:        "Analyzer",
			RepoName:    Config.Repo,
			AssetName:   AnalyzerAssetName,
			LibSubpath:  AnalyzerAssetName,
			CachePrefix: "analyzer_",
			CacheSuffix: ".jar",
			BindVersion: AnalyzerBindVersion,
			Version:     Config.Analyzer.Version,
			Override:    Config.Analyzer.JarPath,
		},
		{
			Name:        "Rules",
			RepoName:    Config.Repo,
			AssetName:   RulesAssetName,
			LibSubpath:  "rules",
			CachePrefix: "rules_",
			CacheSuffix: "",
			BindVersion: RulesBindVersion,
			Version:     Config.Rules.Version,
			Unpack:      true,
		},
		{
			Name:        "GoServer",
			RepoName:    Config.Repo,
			AssetName:   GoServerAssetName(),
			LibSubpath:  GoServerAssetName(),
			CachePrefix: GoServerAssetNamePrefix,
			CacheSuffix: goServerCacheSuffix,
			BindVersion: GoServerBindVersion,
			Version:     Config.GoServer.Version,
			Override:    Config.GoServer.Binary,
			Unpack:      false,
		},
	}
}

// ArtifactByKind returns the ArtifactDef matching the given kind (lowercase name).
// Panics if the kind is not found.
func ArtifactByKind(kind string) ArtifactDef {
	for _, a := range Artifacts() {
		if a.Kind() == kind {
			return a
		}
	}
	panic("unknown artifact kind: " + kind)
}
