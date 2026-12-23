# OpenTaint GitLab CI template

Run [OpenTaint](https://github.com/seqra/opentaint) static code analysis in your GitLab CI pipelines.
Generates a SARIF report for code scanning integration or further processing.


### Quick Start

The template uses `ubuntu:24.04` by default. Choose a Linux image with Bash, GNU coreutils, Git, curl, jq 1.6 or later, tar, and valid CA certificates.
On Debian and Ubuntu the template uses `apt-get` to install missing tools.

For Go, use OpenTaint CLI v0.5.0 or later and choose an image with Go 1.25 or later on `PATH`. The scanner needs access to the project's Go modules and the dependencies of its built-in models.

### Example: Run OpenTaint

```yaml
include:
  - remote: https://raw.githubusercontent.com/seqra/opentaint/gitlab/v0/gitlab/opentaint.gitlab-ci.yml

stages:
  - analysis

opentaint-job:
  extends: .opentaint-template
  image: ubuntu:24.04
  variables:
    PROJECT_ROOT: "."
```


### Scan a Go project in a subdirectory

```yaml
include:
  - remote: https://raw.githubusercontent.com/seqra/opentaint/gitlab/v0/gitlab/opentaint.gitlab-ci.yml

stages:
  - analysis

opentaint-job:
  extends: .opentaint-template
  image: golang:1.27
  variables:
    PROJECT_ROOT: "services/api"
```

### All Inputs

```yaml
include:
  - remote: https://raw.githubusercontent.com/seqra/opentaint/gitlab/v0/gitlab/opentaint.gitlab-ci.yml

stages:
  - analysis

opentaint-job:
  extends: .opentaint-template
  image: ubuntu:24.04
  variables:
    # Relative path to the root of the analyzed project
    PROJECT_ROOT: "."
    # OpenTaint version selector:
    # - latest (latest stable)
    # - v0 (latest stable in major v0)
    # - v0.5 (latest stable in minor v0.5)
    # - v0.5.0 (exact)
    # Default is 'v0'
    OPENTAINT_VERSION: "v0"
    # Comma-separated paths to rule files or directories (e.g., "rules/custom.yml,rules/extra")
    RULES_PATH: "builtin"
    # Comma-separated severity levels to report: note, warning, error
    SEVERITY: "warning,error"
    # Scan timeout
    TIMEOUT: "15m"
    # Java version for compilation (e.g., 8, 11, 17, 21, 25)
    JAVA_VERSION: ""
```


### Scan with a specific Java version

```yaml
include:
  - remote: https://raw.githubusercontent.com/seqra/opentaint/gitlab/v0/gitlab/opentaint.gitlab-ci.yml

stages:
  - analysis

opentaint-job:
  extends: .opentaint-template
  image: ubuntu:24.04
  variables:
    PROJECT_ROOT: "."
    JAVA_VERSION: "25"
```


## Artifacts

The job scans the checked-out sources and publishes `analysis_results/opentaint.sarif` as a job artifact.
Paths in the report are relative to the repository root. For example, scanning `services/api` reports `services/api/main.go` for its `main.go`.

## Version Selection

There are two independent version selectors:

### CI template version

Controlled by the tag in the `include:` URL. Major and minor tags move to the newest compatible template release. Exact tags remain pinned.

* `gitlab/v0` — latest template in major version 0
* `gitlab/v0.1` — latest template in minor version 0.1
* `gitlab/v0.1.0` — exact template version 0.1.0
* `gitlab/latest` — latest template release

```yaml
include:
  - remote: https://raw.githubusercontent.com/seqra/opentaint/gitlab/v0.1/gitlab/opentaint.gitlab-ci.yml
```

### OpenTaint CLI version

Controlled by the `OPENTAINT_VERSION` variable. This determines which release of the analysis engine is downloaded at runtime.

* `latest` — always use the latest stable release
* `v0` — use the latest stable release in major version 0 (default)
* `v0.5` — use the latest stable patch in minor version 0.5
* `v0.5.0` — pin an exact release

```yaml
variables:
  OPENTAINT_VERSION: "v0"      # latest v0.x.y
  # OPENTAINT_VERSION: "v0.5"  # latest v0.5.x
  # OPENTAINT_VERSION: "v0.5.0"
```


## Troubleshooting

* **Monorepos:** You can analyze only the project you need using `PROJECT_ROOT`.
* **Timeouts:** If the scan times out, increase `TIMEOUT` (e.g., `30m`).
* **Missing tools:** If you see `ERROR: Missing required tools`, set `image:` in your job to a Debian/Ubuntu-based image (e.g., `ubuntu:24.04`) or use a custom image that provides the required tools.

## Changelog

See [CHANGELOG](CHANGELOG.md).

## License
This GitLab CI template is released under the [MIT License](LICENSE).

The [core analysis engine](https://github.com/seqra/opentaint/tree/main/core) is released under the [Apache 2.0 License](../LICENSE.md).
