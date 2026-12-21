# Docker

OpenTaint is available as a [Docker image](https://github.com/seqra/opentaint/pkgs/container/opentaint) for `linux/amd64` and `linux/arm64`. It includes the CLI, analysis components, rules, and Java and Go toolchains.

## Basic scan

Run this command from the project root. It saves `results.sarif` in the current directory.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /project/results.sarif /project
```

The build may need network access to download dependencies. For reproducible builds, pin the image version, for example `ghcr.io/seqra/opentaint:0.5.0`.

## Viewing results

To display code snippets, mount the sources at the same path used during the scan.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint summary --show-findings --show-code-snippets /project/results.sarif
```

See [Viewing results](usage.md#viewing-results) for filters and other display options.

## Custom rules and configuration

Use container paths for files under the project root. This example loads `config.yaml` and adds the rules in `.opentaint/rules` to the built-in ruleset.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan /project --config /project/config.yaml \
  --ruleset builtin --ruleset /project/.opentaint/rules \
  --output /project/results.sarif
```

For rules outside the project, add a mount such as `-v "$HOME/rules:/rules:ro"` before the image name and pass `--ruleset /rules` to the scan.

## Compile once and scan a saved model

Use a saved model to try different rules without rebuilding. The [report paths](usage.md#project-and-project-model-reports) refer to the model's source copies. Use the [basic scan](#basic-scan) for paths in the original repository.

Compile into a new directory on the host.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint compile /project --output /project/.opentaint/project
```

Scan the model with the same image. The report appears in `.opentaint/project/opentaint.sarif`.

```bash
docker run --rm -v "$PWD/.opentaint/project:/model" ghcr.io/seqra/opentaint:latest \
  opentaint scan --project-model /model
```

## CI/CD examples

### GitHub Actions

For repositories with multiple projects, the [OpenTaint GitHub Action](https://github.com/seqra/opentaint/tree/main/github) combines their results into one SARIF run for GitHub code scanning.

To run the image directly for a single project, use this workflow.

```yaml
on: workflow_dispatch

jobs:
  security-scan:
    runs-on: ubuntu-latest
    permissions:
      contents: read
      security-events: write
    container:
      image: ghcr.io/seqra/opentaint:latest
    steps:
      - uses: actions/checkout@v6
      - run: opentaint scan --output results.sarif .
      - uses: github/codeql-action/upload-sarif@v4
        with:
          sarif_file: results.sarif
```

### GitLab CI

This job saves the SARIF report as a pipeline artifact. You can also use the [GitLab template](https://github.com/seqra/opentaint/tree/main/gitlab).

```yaml
opentaint-scan:
  image: ghcr.io/seqra/opentaint:latest
  script:
    - opentaint scan --output results.sarif .
  artifacts:
    paths:
      - results.sarif
```

## Troubleshooting

- **Permission denied** — Check that the container can write to the mounted output directory.
- **Out of memory** — Increase the container memory limit and set the analyzer heap with `opentaint scan --max-memory 16G /project`.
- **Build or scan failed** — Add `--debug` to the scan command. See [Troubleshooting](troubleshooting.md).
