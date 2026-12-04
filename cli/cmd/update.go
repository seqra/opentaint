package cmd

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/seqra/opentaint/internal/version"
	"github.com/spf13/cobra"
)

var (
	updateCheck bool
	updateYes   bool
)

var updateCmd = &cobra.Command{
	Use:   "update [<version>]",
	Short: "Update opentaint to the latest version",
	Long:  "Update opentaint to the latest version or to <version>.\n\nArguments:\n  [<version>]  Release to update to, such as 1.2.3 (default: the latest release)",
	Args:  cobra.MaximumNArgs(1),
	Run: func(cmd *cobra.Command, args []string) {
		method, exePath := utils.DetectInstallMethod()

		switch method {
		case utils.InstallMethodHomebrew:
			out.Print("opentaint was installed via Homebrew")
			out.Suggest("To update, run:", utils.UpdateCommand(method))
			return
		case utils.InstallMethodNpm:
			out.Print("opentaint was installed via npm")
			out.Suggest("To update, run:", utils.UpdateCommand(method))
			return
		}

		currentVersion := version.GetVersion()
		if currentVersion == "dev" || currentVersion == "" {
			out.Warn("Skipped the update of a development build")
			return
		}

		var targetVersion, targetTag string
		var err error

		if len(args) > 0 {
			targetVersion = args[0]
			if strings.HasPrefix(targetVersion, "v") {
				targetTag = targetVersion
				targetVersion = targetVersion[1:]
			} else {
				targetTag = "v" + targetVersion
			}
		} else {
			err = out.RunWithSpinner("Checking for updates", func() error {
				var checkErr error
				targetVersion, targetTag, checkErr = utils.GetLatestRelease(globals.Config.Owner, globals.Config.Repo, globals.Config.Github.Token)
				return checkErr
			})
			if err != nil {
				out.Fatal("Failed to check for updates", err)
			}
			out.Blank()
		}

		cmp, err := version.CompareVersions(currentVersion, targetVersion)
		if err != nil {
			out.Warnf("Cannot compare version %s with %s", currentVersion, targetVersion)
			out.Printf("Current version %s, latest version %s", currentVersion, targetVersion)
			if !updateYes {
				out.Suggest("To proceed anyway, run:", rerun("yes", "--yes"))
				return
			}
			// With --yes the update goes on to a version that cannot be compared.
			cmp = -1
		}

		if cmp == 0 {
			out.Printf("opentaint is already up to date (v%s)", currentVersion)
			return
		}

		if cmp > 0 {
			out.Warn(fmt.Sprintf("Skipped the update to v%s", targetVersion),
				fmt.Sprintf("it is older than the installed v%s, and downgrades are not supported", currentVersion))
			return
		}

		if updateCheck {
			out.Section("Update Available").
				Field("Current version", fmt.Sprintf("v%s", currentVersion)).
				Field("Latest version", fmt.Sprintf("v%s", targetVersion)).
				Render()
			out.Suggest("To update, run:", "opentaint update")
			return
		}

		out.Section("OpenTaint Update").
			Field("Current version", fmt.Sprintf("v%s", currentVersion)).
			Field("New version", fmt.Sprintf("v%s", targetVersion)).
			Render()

		if !updateYes {
			if !out.Confirm("Proceed with update?", false) {
				out.Print("Update cancelled")
				return
			}
		}

		tmpDir, err := os.MkdirTemp("", "opentaint-update-*")
		if err != nil {
			out.Fatal("Failed to create a temporary directory", err)
		}
		// The download shows its own progress bar.
		archivePath, err := utils.DownloadReleaseArchive(globals.Config.Owner, globals.Config.Repo, targetTag, globals.Config.Github.Token, tmpDir, globals.Config.SkipVerify, out)
		if err != nil {
			// out.Fatal exits past the deferred calls, so the directory goes before it.
			_ = os.RemoveAll(tmpDir)
			out.Fatal("Failed to download the release", err)
		}

		installDir := filepath.Dir(exePath)
		err = out.RunWithSpinner("Installing v"+targetVersion, func() error {
			return utils.SelfUpdate(archivePath, installDir)
		})
		_ = os.RemoveAll(tmpDir)
		if err != nil {
			out.Fatal("Failed to install the update", err)
		}

		out.Successf("Updated to v%s", targetVersion)
		out.Suggest("To clean up old artifacts, run:", "opentaint prune")
	},
}

func init() {
	rootCmd.AddCommand(updateCmd)

	updateCmd.Flags().BoolVar(&updateCheck, "check", false, "Check for updates without downloading")
	updateCmd.Flags().BoolVar(&updateYes, "yes", false, "Skip the confirmation prompt")
}
