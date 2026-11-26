package cmd

import (
	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/utils/java"
)

// requireAnalyzer returns the path of the analyzer JAR, which it downloads when it is missing, or
// stops the command.
func requireAnalyzer() string {
	path, err := ensureArtifactJar(globals.ArtifactByKind("analyzer"))
	if err != nil {
		fail("Failed to get the analyzer", err)
	}
	return path
}

// requireAnalyzerJava returns the Java that runs the analyzer, or stops the command.
func requireAnalyzerJava() java.JavaRunner {
	javaRunner := java.NewJavaRunner().
		WithSkipVerify(globals.Config.SkipVerify).
		WithDebugOutput(out.DebugStream("Analyzer")).
		WithImageType(java.AdoptiumImageJRE).
		TrySpecificVersion(globals.DefaultJavaVersion)
	if _, err := javaRunner.EnsureJava(); err != nil {
		fail("Failed to find Java for the analyzer", err)
	}
	return javaRunner
}

// requireAutobuilder returns the path of the autobuilder JAR and the Java that runs it, or stops
// the command.
func requireAutobuilder() (string, java.JavaRunner) {
	jarPath, err := ensureAutobuilderAvailable()
	if err != nil {
		fail("Failed to get the autobuilder", err)
	}
	javaRunner := newAutobuilderJavaRunner()
	if _, err := javaRunner.EnsureJava(); err != nil {
		fail("Failed to find Java for the autobuilder", err)
	}
	return jarPath, javaRunner
}

func newAutobuilderJavaRunner() java.JavaRunner {
	return java.NewJavaRunner().
		WithSkipVerify(globals.Config.SkipVerify).
		WithDebugOutput(out.DebugStream("Autobuilder")).
		TrySystem().
		TrySpecificVersion(globals.Config.Java.Version)
}
