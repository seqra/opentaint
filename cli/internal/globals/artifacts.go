package globals

import (
	"runtime"
	"strings"
)

// ArtifactDef declaratively describes a downloadable artifact.
type ArtifactDef struct {
	Kind        string // ID in the code and the health flag; release tags start with Kind + "/"
	Name        string // name in a sentence ("analyzer", "Go server")
	RepoName    string // GitHub repository name
	AssetName   string // GitHub release asset filename
	LibSubpath  string // path relative to lib/ directory
	CachePrefix string // cache filename prefix ("analyzer_")
	CacheSuffix string // cache filename suffix (".jar", "")
	BindVersion string // compile-time bind version
	Version     string // user-configured version
	Override    string
	Unpack      bool // unpack tar.gz; also implies dir-based cache entry
	Executable  bool // the downloaded file and the override must be executable
}

// CacheName returns the cache filename/dirname for this artifact version.
func (a ArtifactDef) CacheName() string {
	return a.CachePrefix + a.Version + a.CacheSuffix
}

// BuiltinRulesetLabel is the Label of the built-in ruleset.
const BuiltinRulesetLabel = "Built-in ruleset"

// Label is the name of the artifact at the start of a line: "Analyzer", "Go server".
func (a ArtifactDef) Label() string {
	return strings.ToUpper(a.Name[:1]) + a.Name[1:]
}

// TagPrefix is the release tag prefix of the artifact, such as "analyzer/".
func (a ArtifactDef) TagPrefix() string {
	return a.Kind + "/"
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
			Kind:        "autobuilder",
			Name:        "autobuilder",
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
			Kind:        "analyzer",
			Name:        "analyzer",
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
			Kind:        "rules",
			Name:        "built-in ruleset",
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
			Kind:        "go-server",
			Name:        "Go server",
			RepoName:    Config.Repo,
			AssetName:   GoServerAssetName(),
			LibSubpath:  GoServerAssetName(),
			CachePrefix: GoServerAssetNamePrefix,
			CacheSuffix: goServerCacheSuffix,
			BindVersion: GoServerBindVersion,
			Version:     Config.GoServer.Version,
			Override:    Config.GoServer.Binary,
			Executable:  true,
		},
	}
}

// ArtifactByKind returns the ArtifactDef matching the given kind.
// Panics if the kind is not found.
func ArtifactByKind(kind string) ArtifactDef {
	for _, a := range Artifacts() {
		if a.Kind == kind {
			return a
		}
	}
	panic("unknown artifact kind: " + kind)
}
