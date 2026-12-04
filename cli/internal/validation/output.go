package validation

import (
	"fmt"
	"path/filepath"

	"github.com/seqra/opentaint/internal/sarif"
	"github.com/seqra/opentaint/internal/utils/project"
)

func ValidateProjectModelOutput(outputDir string) (*project.Config, error) {
	if err := requireDirExists(outputDir, "output project model directory"); err != nil {
		return nil, err
	}

	projectModelFile := filepath.Join(outputDir, "project.yaml")
	if _, err := requireFileExists(projectModelFile, "project model file"); err != nil {
		return nil, err
	}

	return project.LoadConfig(outputDir)
}

func ValidateSarifOutput(absSarifPath string) (*sarif.Report, error) {
	info, err := requireFileExists(absSarifPath, "sarif output file")
	if err != nil {
		return nil, err
	}
	if info.Size() == 0 {
		return nil, fmt.Errorf("SARIF report `%s` is empty", absSarifPath)
	}

	report, err := sarif.LoadReport(absSarifPath)
	if err != nil {
		return nil, fmt.Errorf("failed to parse SARIF report `%s`: %w", absSarifPath, err)
	}
	if len(report.Runs) == 0 {
		return nil, fmt.Errorf("SARIF report `%s` has no runs", absSarifPath)
	}

	return report, nil
}
