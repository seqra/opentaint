# Docker

OpenTaint is available as a [Docker image](https://github.com/seqra/opentaint/pkgs/container/opentaint). It includes the CLI, analysis components, rules, and Java and Go toolchains.

## Basic scan

Run this command from the project root. It saves `opentaint.sarif` in the current directory.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /project/opentaint.sarif /project
```

The build may need network access to download dependencies. For reproducible builds, pin the image version, for example `ghcr.io/seqra/opentaint:0.5.0`.

## Viewing results

To display code snippets, mount the sources at the same path used during the scan.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint summary --show-findings --show-code-snippets /project/opentaint.sarif
```

## Custom rules and configuration

Use container paths for files under the project root. This example loads `config.yaml` and adds the rules in `.opentaint/rules` to the built-in ruleset.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan /project --config /project/config.yaml \
  --ruleset builtin --ruleset /project/.opentaint/rules \
  --output /project/opentaint.sarif
```

For rules outside the project, add a mount such as `-v "$HOME/rules:/rules:ro"` before the image name and pass `--ruleset /rules` to the scan.

## Compile once and scan a saved model

Use a saved model to try different rules without rebuilding. The report points to the source copies in the model. For paths in the original repository, scan the project directly.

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

We recommend the [OpenTaint GitHub Action](https://github.com/seqra/opentaint/tree/main/github). It handles SARIF uploads and combines results from multiple projects into a single run for GitHub code scanning.

For a single project, you can also run the Docker image directly.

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
      - run: opentaint scan --output opentaint.sarif .
      - uses: github/codeql-action/upload-sarif@v4
        with:
          sarif_file: opentaint.sarif
```

### GitLab CI

This job saves the SARIF report as a pipeline artifact. You can also use the [GitLab template](https://github.com/seqra/opentaint/tree/main/gitlab).

```yaml
opentaint-scan:
  image: ghcr.io/seqra/opentaint:latest
  script:
    - opentaint scan --output opentaint.sarif .
  artifacts:
    paths:
      - opentaint.sarif
```

## Troubleshooting

- **Permission denied** — Check that the container can write to the mounted output directory.
- **Out of memory** — Increase the container memory limit and set the analyzer heap with `opentaint scan --max-memory 16G /project`.
- **Build or scan failed** — Add `--debug` to the scan command.
