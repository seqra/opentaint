package cmd

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
)

// ensureArtifact returns the absolute path of the artifact and downloads it when no tier has
// it. An override path is checked, never changed.
func ensureArtifact(def globals.ArtifactDef) (string, error) {
	var path string
	var err error
	if def.Override != "" {
		path, err = checkOverride(def)
	} else {
		path, err = ensureDownloaded(def)
	}
	if err != nil {
		return "", err
	}
	output.LogDebugf("Using the %s at %s, version %s", def.Name, path, utils.ArtifactVersion(def))
	return filepath.Abs(path)
}

func ensureAutobuilderAvailable() (string, error) {
	return ensureArtifact(globals.ArtifactByKind("autobuilder"))
}

func ensureGoServerAvailable() (string, error) {
	return ensureArtifact(globals.ArtifactByKind("go-server"))
}

// ensureDownloaded returns the path of the artifact in the tiers and downloads it there when it
// is absent.
func ensureDownloaded(def globals.ArtifactDef) (string, error) {
	path, err := utils.ArtifactPath(def)
	if err != nil {
		return "", fmt.Errorf("failed to construct path to the %s: %w", def.Name, err)
	}
	if _, err := os.Stat(path); err == nil {
		return path, ensureExecutable(def, path)
	} else if !errors.Is(err, os.ErrNotExist) {
		return "", fmt.Errorf("failed to check %s at %s: %w", def.Name, path, err)
	}
	if !out.IsInteractive() {
		out.Blank()
		if def.Version == "" {
			out.Printf("Downloading %s", def.Name)
		} else {
			out.Printf("Downloading %s version %s", def.Name, def.Version)
		}
	}
	if err := downloadArtifact(def, path); err != nil {
		return "", fmt.Errorf("failed to download %s: %w", def.Name, err)
	}
	if !out.IsInteractive() {
		out.Printf("Downloaded %s to `%s`", def.Name, path)
	}
	return path, ensureExecutable(def, path)
}

// downloadArtifact downloads the release asset of the artifact to path.
func downloadArtifact(def globals.ArtifactDef, path string) error {
	download := utils.DownloadGithubReleaseAsset
	if def.Unpack {
		download = utils.DownloadAndUnpackGithubReleaseAsset
	}
	return download(globals.Config.Owner, def.RepoName, def.Version, def.AssetName, path, globals.Config.Github.Token, globals.Config.SkipVerify, out)
}

// notExecutableError is the error of a file that has no executable bit.
type notExecutableError struct{ path string }

func (e notExecutableError) Error() string {
	return fmt.Sprintf("`%s` is not executable", e.path)
}

// checkOverride returns the absolute path of the override of the artifact. It fails when the file
// does not exist, is a directory, or is not executable while the artifact must be.
func checkOverride(def globals.ArtifactDef) (string, error) {
	path := def.Override
	info, err := os.Stat(path)
	if errors.Is(err, os.ErrNotExist) {
		return "", fmt.Errorf("`%s` does not exist", path)
	}
	if err != nil {
		return "", err
	}
	if info.IsDir() {
		return "", fmt.Errorf("`%s` is a directory", path)
	}
	if def.Executable && runtime.GOOS != "windows" && info.Mode()&0o111 == 0 {
		return "", notExecutableError{path}
	}
	return filepath.Abs(path)
}

// ensureExecutable sets the executable bits of an executable artifact only when none is set: a
// binary that root installed is executable, and the user cannot chmod it.
func ensureExecutable(def globals.ArtifactDef, path string) error {
	if !def.Executable || runtime.GOOS == "windows" {
		return nil
	}
	info, err := os.Stat(path)
	if err != nil {
		return err
	}
	if info.Mode()&0o111 != 0 {
		return nil
	}
	if err := os.Chmod(path, info.Mode().Perm()|0o755); err != nil {
		return fmt.Errorf("failed to make the %s executable: %w", def.Name, err)
	}
	return nil
}
