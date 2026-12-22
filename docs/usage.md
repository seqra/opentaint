# Usage

If you have Node.js, you can run OpenTaint without installing the CLI globally. Use `npx @seqra/opentaint` in place of `opentaint`, for example `npx @seqra/opentaint scan`.

## Scanning projects

Run a scan from the project root and list the findings.

```bash
opentaint scan
opentaint summary .opentaint/results/report.sarif --show-findings
```

OpenTaint detects Maven and Gradle builds for Java and Kotlin. It finds Go modules by their `go.mod` files.

To scan several projects together, run `opentaint scan` from their common parent. OpenTaint reports failed builds and scans the projects that built successfully. If all builds fail, the scan fails.

### Scanning Go projects

Make sure the project builds locally and `go` is on `PATH`. Discovery skips hidden directories and stops at each `go.mod`, so scan a Go module nested inside another module separately.

### Model caching

The first scan caches a project model in `~/.opentaint/cache/`. Subsequent scans reuse it. After changing sources or dependencies, rebuild the model with `--recompile`.

```bash
opentaint scan --recompile
```

### Common scan options

```bash
# Write the report to a specific file
opentaint scan --output opentaint.sarif .

# Increase the memory limit and timeout
opentaint scan --max-memory 16G --timeout 20m .

# Run only error-level rules
opentaint scan --severity error .
```

Run `opentaint scan --help` for the available flags. See [Configuration](configuration.md) to reuse settings across scans.

## Viewing results

These examples use the report saved with `--output opentaint.sarif`.

```bash
# Show the scan summary
opentaint summary opentaint.sarif

# Inspect findings with full data flows and source snippets
opentaint summary opentaint.sarif --show-findings --verbose-flow --show-code-snippets

# Show errors in a particular directory
opentaint summary opentaint.sarif --show-findings --severity error --path "src/main/**"

# Filter the report by rule name
opentaint summary opentaint.sarif --show-findings --rule-id sql-injection
```

Run `opentaint summary --help` for more filters. You can also open the report in VS Code with the [SARIF Viewer](https://marketplace.visualstudio.com/items?itemName=MS-SarifVSCode.sarif-viewer) extension.

## Rule selection

Use `--rule-id` to select rules before scanning or `--exclude-rule-id` to skip them. Both flags accept full IDs and Semgrep-style IDs.

```bash
# Select one built-in rule
opentaint scan . --rule-id go.security.sql-injection

# Add custom rules to the built-in ruleset
opentaint scan . --ruleset builtin --ruleset ./rules
```

Specifying `--ruleset` replaces the default ruleset. Omit `--ruleset builtin` to run only your own rules. If no rules remain after filtering, the scan exits with code 1 and leaves no report.

## Scanning a saved project model

Save a [project model](project-model.md) to run multiple scans on the same copy of the sources.

### opentaint compile

The default output directory is `.opentaint/project`. To compile again, choose a new directory with `--output`.

```bash
opentaint compile .
opentaint scan --project-model .opentaint/project
```

If you already have [compiled Java classes or JARs](classes-and-jars-analysis.md), use `opentaint project` to create the model.

### Project and project model reports

| Command | Default report path | Files referenced by SARIF |
|---------|---------------------|---------------------------|
| `opentaint scan .` | `.opentaint/results/report.sarif` | Original sources under the project root |
| `opentaint scan --project-model .opentaint/project` | `.opentaint/project/opentaint.sarif` | Source copies in the compiled model |

A source scan reports paths such as `services/api/main.go` even when it uses the cache. A model scan reports the same file as `go_0/main.go`. The `--output` flag changes where the report is saved without changing the paths inside it.

## CI/CD integration

Use the [OpenTaint GitHub Action](https://github.com/seqra/opentaint/tree/main/github) or [GitLab CI template](https://github.com/seqra/opentaint/tree/main/gitlab) to scan the checked-out sources. On GitHub, enable `upload-sarif` and grant `security-events: write` to publish findings to code scanning.

### Fail a CI job on findings

By default, a completed scan returns 0 even if it finds issues. Use `--error-on-findings` to fail on any finding or `--error-on-severity` to fail only on selected levels.

```bash
# Report warnings and errors, but fail only on errors
opentaint scan . --error-on-severity error
```

Choose one of the two flags. Each severity that can fail the job must be included in the scan. When the condition is met, OpenTaint writes the report and returns 2.

## Custom rules and models

### opentaint model

Use a [pass-through model](models/passthrough-models.md) for simple transfers between arguments, fields, and return values. For callbacks and other control flow, create a dataflow model in [Java](models/dataflow-models.md) or [Go](../model/go/dataflow/README.md).

```bash
opentaint model init .opentaint/dataflow/my-model --language java \
  --dependency "io.projectreactor:reactor-core:3.8.5"

# After writing the model, apply it to a scan
opentaint scan . --dataflow-models .opentaint/dataflow/my-model
```

For Go, use `--language go` and specify dependencies as `module@version`. To load YAML models, use `--passthrough-models`.

### opentaint test

Create a separate test project for each language. List positive and negative samples in `rule-test.yaml`. Recompile the test project after editing the samples or YAML.

Both test commands write `test-result.json`. A run can return 0 even when every sample was skipped. In CI, check the `success` and `skipped` arrays.

#### Rule tests

```bash
opentaint test rule init .opentaint/test-projects/my-rule --language java --sinks-only
```

Add samples to the generated `sinks` project, compile it with `opentaint compile`, then use `opentaint test rule run`. The [rule testing guide](rules/writing-rules.md#validation-workflow) shows how to run tests and investigate missing findings.

#### Model tests

```bash
opentaint test model init .opentaint/test-projects/my-model --language java \
  --dependency "io.projectreactor:reactor-core:3.8.5"
```

Use the same library version as the model. Compile the samples, then pass the model to `opentaint test model run` with `--dataflow-models` or `--passthrough-models`. See the [Java example](models/dataflow-models.md#testing).

## Exit codes

| Code | Meaning |
|------|---------|
| `0` | Scan completed without meeting a failure condition, or no tests failed |
| `1` | Command failed, for example because of invalid input or a failed build |
| `2` | Findings met the configured failure condition, or a test produced a false positive or false negative |
| `252` | Unhandled analyzer error |
| `253` | Analyzer ran out of memory |
| `254` | Analysis timed out |
| `255` | Invalid project model configuration |
