# Docker Usage

The OpenTaint Docker image includes the Java and Go toolchains. Allow the container to download missing project dependencies and the Go modules used by built-in dataflow models.


## Quick Start

Pull the image and scan a project:

```bash
docker pull ghcr.io/seqra/opentaint:latest

docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /output/results.sarif /project
```


## Pulling the Image

The OpenTaint Docker image is available from GitHub Container Registry.

Pull the latest version:
```bash
docker pull ghcr.io/seqra/opentaint:latest
```

Pull a specific version (recommended for reproducible builds):
```bash
docker pull ghcr.io/seqra/opentaint:0.5.0
```

**Available platforms:** `linux/amd64`, `linux/arm64`


## Running Scans

### Basic Scan

Mount your project directory and an output directory, then run the scan:

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /output/results.sarif /project
```

**Volume mounts explained:**
- `/path/to/your/project:/project` - Mounts the source project at `/project`
- `/path/to/output:/output` - Mounts a directory for the SARIF output file

### Scan with Custom Ruleset

To use a custom ruleset, mount it as an additional volume:

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  -v /path/to/rules:/rules \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --ruleset /rules/custom-rules.yaml --output /output/results.sarif /project
```

### Scan with Increased Memory

For large projects, increase the analyzer memory:

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --max-memory 16G --output /output/results.sarif /project
```

### Scan with Configuration File

Mount a configuration file to customize behavior:

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  -v /path/to/config.yaml:/config/opentaint.yaml \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --config /config/opentaint.yaml --output /output/results.sarif /project
```

### Two-Step Workflow: Compile and Scan

Separating compilation from scanning lets you debug build issues independently and reuse a project model for multiple scans with different rulesets. The report refers to the saved copy of the sources. For reports that refer to the files in your repository, use the [basic scan](#basic-scan).

First, compile the project into a new directory under the output mount.

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint compile --output /output/model /project
```

Then scan the saved model with the same image.

```bash
docker run --rm \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --project-model /output/model --output /output/results.sarif
```

## Viewing Results

SARIF records paths inside the container. To see code snippets, mount the sources or the model at the same path you used for the scan. For the basic scan, run the following command.

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint summary --show-findings --show-code-snippets /output/results.sarif
```

See [Viewing Results](usage.md#viewing-results) for more ways to filter the report.


## Image Details

- **Working directory:** `/home/opentaint`
- **Pre-installed components:**
  - OpenTaint CLI
  - OpenTaint autobuilder and analyzer JARs
  - Go server, Go toolchain, and C compiler
  - Security rules
  - Java runtime (Temurin JDK)


## CI/CD Examples

### GitHub Actions

```yaml
jobs:
  security-scan:
    runs-on: ubuntu-latest
    permissions:
      contents: read
      security-events: write
    container:
      image: ghcr.io/seqra/opentaint:latest
    steps:
      - uses: actions/checkout@v4

      - name: Run OpenTaint scan
        run: opentaint scan --output results.sarif .

      - name: Upload SARIF results
        uses: github/codeql-action/upload-sarif@v4
        with:
          sarif_file: results.sarif
```

> **Note:** When scanning several projects together, use the [OpenTaint GitHub Action](https://github.com/seqra/opentaint/tree/main/github). It combines the results into one SARIF run for GitHub code scanning.

### GitLab CI

```yaml
opentaint-scan:
  image: ghcr.io/seqra/opentaint:latest
  script:
    - opentaint scan --output results.sarif .
  artifacts:
    paths:
      - results.sarif
```

> **Note:** For a more streamlined GitLab integration, see [GitLab template](https://github.com/seqra/opentaint/tree/main/gitlab).


## Troubleshooting

### Permission Issues

If you encounter permission errors when writing output files, ensure the output directory exists and is writable:

```bash
mkdir -p /path/to/output
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /output/results.sarif /project
```

### Verbose Logging

Enable debug logging to troubleshoot issues:

```bash
docker run --rm \
  -v /path/to/your/project:/project \
  -v /path/to/output:/output \
  ghcr.io/seqra/opentaint:latest \
  opentaint scan --debug --output /output/results.sarif /project
```

### View Available Commands

```bash
docker run --rm ghcr.io/seqra/opentaint:latest opentaint --help
docker run --rm ghcr.io/seqra/opentaint:latest opentaint scan --help
```
