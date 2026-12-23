# OpenTaint GitHub Action

Scan Java, Kotlin, and Go projects with [OpenTaint](https://github.com/seqra/opentaint) and optionally upload the SARIF report to GitHub code scanning.


## Usage

> **Note:** The action expects a Linux runner with Bash, GNU coreutils, and jq 1.6 or later.

### Prerequisites

Set up the runner to build the project before running OpenTaint. For Go, make sure Go 1.25 or later is on `PATH` and the runner can download Go modules for the project and the built-in models. Allow access to private dependencies when needed.

### Quick Start

```yaml
name: OpenTaint Analysis
on:
    workflow_dispatch

jobs:
  opentaint:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout your repository
        uses: actions/checkout@v6

      - name: Run OpenTaint code analysis
        uses: seqra/opentaint/github@github/v0
```


### Scan and upload to GitHub code scanning alerts

```yaml
name: OpenTaint Analysis
on:
    workflow_dispatch

# Required for Code Scanning upload
permissions:
  contents: read
  security-events: write

jobs:
  opentaint:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout your repository
        uses: actions/checkout@v6

      - name: Run OpenTaint code analysis
        uses: seqra/opentaint/github@github/v0
        with:
          upload-sarif: 'true'
          artifact-name: 'sarif'
```


### Scan a Go module in a subdirectory

Choose a toolchain that supports the Go version in the module's `go.mod`. Paths in the report include the `services/api/` prefix.

```yaml
name: OpenTaint Go Analysis
on:
    workflow_dispatch

jobs:
  opentaint:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v6
      - uses: actions/setup-go@v6
        with:
          go-version: "1.27.x"
          cache-dependency-path: services/api/go.sum
      - uses: seqra/opentaint/github@github/v0
        with:
          project-root: services/api
```

### Scan with a specific Java version

```yaml
name: OpenTaint Analysis
on:
    workflow_dispatch

jobs:
  opentaint:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout your repository
        uses: actions/checkout@v6

      - name: Run OpenTaint code analysis
        uses: seqra/opentaint/github@github/v0
        with:
          java-version: '25'
```


### All Inputs

```yaml
name: OpenTaint Analysis
on:
    workflow_dispatch

# Required for Code Scanning upload
permissions:
  contents: read
  security-events: write

jobs:
  opentaint:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout your repository
        uses: actions/checkout@v6

      - name: Run OpenTaint code analysis
        uses: seqra/opentaint/github@github/v0
        with:
            # Relative path under $GITHUB_WORKSPACE to the root of the analyzed project
            project-root: '.'

            # Should opentaint-action upload sarif to GitHub Code Security
            upload-sarif: 'false'

            # OpenTaint version selector:
            # - latest (latest stable)
            # - v0 (latest stable in major v0)
            # - v0.1 (latest stable in minor v0.1)
            # - v0.1.0 (exact)
            # Default is 'v0'
            opentaint-version: 'v0'

            # Paths to custom rules directories (comma-separated)
            # By default it uses builtin rules
            rules-path: 'builtin'

            # Name of uploaded artifact
            artifact-name: 'opentaint.sarif'

            # Enable debug output ('true' or 'false')
            debug: 'false'

            # Scan timeout
            timeout: '15m'

            # Severity levels to report (comma-separated)
            # Valid values: note, warning, error
            severity: 'warning,error'

            # Java version for compilation (e.g., 8, 11, 17, 21, 25)
            # By default uses the CLI default
            java-version: ''
```


## Artifacts

The action builds the sources at `project-root` on each invocation. It reports paths relative to the repository root and combines results from all detected projects into one SARIF run.

* By default, the workflow uploads an artifact named `opentaint.sarif`. Set `artifact-name` to change the name or `upload-artifact: 'false'` to skip this step.
* Set `upload-sarif: 'true'` to send the same report to **Security → Code scanning alerts** in your repository.


## Version Selection

There are two independent version selectors.

### GitHub Action version

The tag after `@` selects the integration code. Major and minor tags move to the newest compatible release. Exact tags remain pinned:

* `github/v0` — latest action in major version 0
* `github/v0.4` — latest action in minor version 0.4
* `github/v0.4.5` — exact action version 0.4.5

```yaml
uses: seqra/opentaint/github@github/v0.4
```

### OpenTaint CLI version

`opentaint-version` supports flexible selectors so you do not need to update this action for every OpenTaint release:

* `latest` - always use the latest stable release
* `v0` - use the latest stable release in major version 0 (default)
* `v0.4` - use the latest stable patch in minor version 0.4
* `v0.4.5` - pin an exact release

Examples:

```yaml
with:
  opentaint-version: 'v0'      # latest v0.x.y
  # opentaint-version: 'v0.4'  # latest v0.4.x
  # opentaint-version: 'v0.4.5'
```


## Permissions

* For **artifact upload**: default permissions are fine.
* For **Code Scanning upload**: add

  ```yaml
  permissions:
    contents: read
    security-events: write
  ```


## Troubleshooting

* **Java builds:** OpenTaint can download a JDK for compilation. If your project requires a specific Java version, set the `java-version` input (e.g., `java-version: '17'`).
* **Monorepos:** You can analyze only the project you need using `project-root`.
* **Timeouts:** If the scan times out, increase `timeout` (e.g., `30m`).


## Changelog
See [CHANGELOG](CHANGELOG.md).


## License
This GitHub action is released under the [MIT License](LICENSE).

The [core analysis engine](https://github.com/seqra/opentaint/tree/main/core) is released under the [Apache 2.0 License](../LICENSE.md).
