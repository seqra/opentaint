# Usage

> With [npx](installation.md#npm), replace `opentaint` with `npx @seqra/opentaint` in any example.

## Scanning Projects

Run these commands from the project root.

```bash
opentaint scan
opentaint summary .opentaint/results/report.sarif --show-findings
```

OpenTaint detects Maven and Gradle builds for Java and Kotlin. It finds Go modules by their `go.mod` files.

In a repository with multiple projects, OpenTaint reports failed builds and scans the projects that built successfully. If all builds fail, the scan fails.

### Scanning Go projects

Make sure your project builds locally with the [Go toolchain](installation.md#prerequisites). To scan sibling modules together, run `opentaint scan` from their common parent. Discovery skips hidden directories and stops at each `go.mod`, so scan nested modules separately.

### Common scan options

```bash
# Write to a specific report file
opentaint scan --output results.sarif /path/to/project

# Increase the memory limit and timeout
opentaint scan --max-memory 16G --timeout 20m .

# Run only error-level rules
opentaint scan --severity error .

# Include custom rules
opentaint scan --ruleset builtin --ruleset ./rules.yaml .
```

### Project and project model reports

| Command | Default report path | Files referenced by SARIF |
|---------|---------------------|---------------------------|
| `opentaint scan .` | `.opentaint/results/report.sarif` | Original sources under the project root |
| `opentaint scan --project-model .opentaint/project` | `.opentaint/project/opentaint.sarif` | Source copies in the compiled model |

A source scan uses the project root as the SARIF base (`%SRCROOT%`), including when it [reuses a cached model](#model-caching). For example, two modules can have findings in `services/api/main.go` and `tools/gen/main.go`. Use a source scan for repository reports in CI.

A model scan uses the directory containing `project.yaml` as its base. The same files might appear as `go_0/main.go` and `go_1/main.go`. You can move the model before scanning it. Use the same Go installation path when scanning a saved Go model. See [Project model fields](classes-and-jars-analysis.md#go-project-fields).

In either mode, `--output` changes where the report is written. The scan target still determines the source paths inside the report.

## Viewing Results

These examples use a report saved with `--output results.sarif`. For a default source scan, use `.opentaint/results/report.sarif` instead.

```bash
# Summary
opentaint summary results.sarif

# With all findings
opentaint summary --show-findings results.sarif

# With full code flow and code snippets
opentaint summary --show-findings --verbose-flow --show-code-snippets results.sarif

# Only error-level findings in a path, with up to 3 nesting levels of flow
opentaint summary results.sarif --severity error --path "src/main/**" --max-nesting-level 3 --show-findings

# Focus a single rule by its leaf name
opentaint summary results.sarif --rule-id sql-injection --show-findings

# Group the listing by severity
opentaint summary results.sarif --group-by severity --show-findings

# Show all code flows for findings with multiple paths
opentaint summary results.sarif --show-findings --code-flow all

# Re-triage a single finding by its partial fingerprint (the abbrev shown as
# the finding header in the listing)
opentaint summary results.sarif --show-findings --partial-fingerprint deadbeefcafe
```

### IDE Integration

Open `results.sarif` with the [SARIF Viewer](https://marketplace.visualstudio.com/items?itemName=MS-SarifVSCode.sarif-viewer) VS Code extension.

### GitHub Integration

The [OpenTaint GitHub Action](https://github.com/seqra/opentaint/tree/main/github) uploads the SARIF report as a workflow artifact by default. To also publish findings to GitHub code scanning, grant the job `security-events: write` and enable `upload-sarif`.

```yaml
on: workflow_dispatch

jobs:
  opentaint:
    runs-on: ubuntu-latest
    permissions:
      contents: read
      security-events: write
    steps:
      - uses: actions/checkout@v6
      - uses: seqra/opentaint/github@github/v0
        with:
          upload-sarif: 'true'
```

### CodeChecker

Use [CodeChecker](https://github.com/Ericsson/codechecker) to track findings across scans.

## Command reference

| Command | Description |
|---------|-------------|
| `opentaint scan` | Analyze projects (auto-detects Maven, Gradle, and Go modules) |
| `opentaint compile` | Save a project model for later scans |
| `opentaint project` | Create a model from precompiled classes or JARs |
| `opentaint summary` | View SARIF analysis results |
| `opentaint health` | Show resolved paths for the analyzer, autobuilder, Go server, rules, and Java runtime |
| `opentaint test rule` | Create, run, and debug detection-rule tests |
| `opentaint test model` | Create and run dataflow-model tests |
| `opentaint model` | Create dataflow model projects |
| `opentaint pull` | Download the analysis components and the Java runtime |
| `opentaint update` | Update to latest version |
| `opentaint prune` | Remove old component versions, cached project models, and logs |

### opentaint scan

With no path, `scan` analyzes the current directory. Subsequent scans [reuse the cached project model](#model-caching). Run `opentaint scan --recompile` after changing sources or dependencies.

| Flag | Description |
|------|-------------|
| `--output`, `-o` | Path to the SARIF report. See [default report paths](#project-and-project-model-reports) |
| `--recompile` | Force recompilation even if a cached project model exists |
| `--project-model` | Directory of a compiled project model. Omit the source path and `--recompile` when you use this flag |
| `--timeout`, `-t` | Timeout for analysis (default: `15m`) |
| `--max-memory` | Maximum analyzer heap size, such as `8G` or `1024m` (default: `8G`) |
| `--severity` | Run only the rules of this severity: `note`, `warning`, or `error` (repeatable, default: `warning` and `error`) |
| `--ruleset` | Rules file or directory, or `builtin` for the built-in ruleset (repeatable, default: `builtin`) |
| `--rule-id` | Run rules matching this full or dotted ID (repeatable). See [Rule selection](#rule-selection) |
| `--exclude-rule-id` | Skip the rule with this ID: full ID or dotted ID (repeatable). See [Rule selection](#rule-selection) |
| `--error-on-findings` | Fail when the scan has findings. See [Fail a CI job on findings](#fail-a-ci-job-on-findings) |
| `--error-on-severity` | Fail on findings of a selected severity (`note`, `warning`, or `error`, repeatable) |
| `--code-flow-limit` | Maximum number of code flows per finding (`0` = unlimited) |
| `--iteration-limit` | Cap the iterative-deepening fact depth at N field accessors (`0` = unlimited) |
| `--semgrep-compatibility-sarif` | Use Semgrep-style dotted rule IDs in the SARIF report (default: `true`) |
| `--dry-run` | Validate inputs and show what would run without compiling or scanning |
| `--log-file` | Path to the log file (default: a timestamped file in `~/.opentaint/logs`) |

#### Rule selection

Use `--rule-id` to select rules before analysis or `--exclude-rule-id` to skip rules. Both flags accept exact IDs. A full ID consists of the rule file path relative to the ruleset and the rule name, separated by a colon. You can also use the dotted ID from the default SARIF report. If several rules share a dotted ID, use the full ID to select just one.

```bash
# Select the same Go rule by its full ID or its dotted ID
opentaint scan . --rule-id go/security/sql-injection.yaml:sql-injection
opentaint scan . --rule-id go.security.sql-injection
```

Repeat either flag for multiple IDs. OpenTaint applies exclusions after selection. See [Selecting rules](configuration.md#selecting-rules) for the corresponding configuration options. To filter an existing report by a leaf name or glob, use [`opentaint summary --rule-id`](#opentaint-summary).

Specifying `--ruleset` replaces the default ruleset. To run both the built-in rules and your own, use `opentaint scan . --ruleset builtin --ruleset ./rules`. If the filters leave no rules to run, the scan [stops without a SARIF report](troubleshooting.md#no-rules-to-run).

#### Fail a CI job on findings

By default, a completed scan exits with code 0 even if it finds issues. Use `--error-on-findings` to fail on any finding or `--error-on-severity` to fail only on particular levels. Choose one of these flags. Each level passed to `--error-on-severity` must also be included in the scan's severity selection, which defaults to `warning` and `error`.

```bash
# Report warnings and errors, and fail only on errors
opentaint scan . --error-on-severity error
```

When a finding meets the failure condition, OpenTaint writes the SARIF report and exits with code 2. Analyzer failures keep their own [exit codes](#exit-codes).

#### Rule-authoring flags

See [Writing high-quality rules](rules/writing-rules.md) for examples and the [model guides](README.md#modeling-dependencies) for library behavior.

| Flag | Description |
|------|-------------|
| `--track-external-methods` | Write external-method coverage files next to the SARIF report |
| `--passthrough-models` | Apply pass-through model YAML files or directories (repeatable) |
| `--dataflow-models` | Dataflow models: a model project, compiled models, or a directory of them (repeatable). See [opentaint model](#opentaint-model) |

Use `--track-external-methods` to investigate missing flows through libraries. Check `dropped-external-methods.yaml` for methods without a model and `approximated-external-methods.yaml` for methods covered by models.

### opentaint health

Show the on-disk paths OpenTaint uses for its dependencies:

```bash
opentaint health
opentaint health --rules
opentaint health --analyzer
```

With no flags, `health` shows the autobuilder, analyzer, Go server, built-in rules, and Java runtime. With a single component flag, it prints only the bare path, which is useful for scripts. It exits with code 1 if a selected component is unavailable. Use `opentaint pull` to download missing components.

| Flag | Description |
|------|-------------|
| `--autobuilder` | Print only the autobuilder JAR path |
| `--analyzer` | Print only the analyzer JAR path |
| `--rules` | Print only the built-in rules path, downloading rules if needed |
| `--go-server` | Print only the Go server path |
| `--runtime` | Print only the Java runtime path |

### opentaint test

Test [rules](#rule-tests) and [models](#model-tests) with small Java or Go programs. Use separate test projects for each language.

1. Run `init` with `--language java` or `--language go`.
2. Add samples and list them in `rule-test.yaml`. A rule should fire on `positive` samples and stay silent on `negative` samples.
3. Compile the test project and run the tests against its model. Recompile after editing the samples or YAML.

In `rule-test.yaml`, separate the rule path and ID with `#`, as in `go/security/my-rule.yaml#my-rule`. Identify Java samples by class and method (`test.MySamples#positive`) and Go samples by import path and function (`test.Positive`).

Results go to `test-result.json` in the `--output` directory or a temporary directory. If any samples ran, the analyzer also writes `test-results.sarif`.

A failed test returns [exit code 2](#exit-codes). A run can return 0 even if every sample was skipped. In CI, check the `success` and `skipped` arrays in `test-result.json`.

#### Rule tests

```bash
opentaint test rule init .opentaint/test-projects/my-rule --language java
# Add the samples to .opentaint/test-projects/my-rule/sinks and list them in its rule-test.yaml.
opentaint compile .opentaint/test-projects/my-rule/sinks -o .opentaint/test-compiled/my-rule/sinks
opentaint test rule run .opentaint/test-compiled/my-rule/sinks \
  --ruleset .opentaint/rules --ruleset .opentaint/test-projects/my-rule/sinks/test-rules
opentaint test rule reachability java/security/my-rule.yaml:my-rule \
  --project-model .opentaint/test-compiled/my-rule/sinks \
  --ruleset builtin --ruleset .opentaint/rules --ruleset .opentaint/test-projects/my-rule/sinks/test-rules
```

`test rule init` creates a `sinks` test project and a `sources` test project. Use `--sinks-only` or `--sources-only` to create one of them. A sink rule test uses a fixed source, and a source rule test uses a fixed sink. The Java helpers are `test.Taint.source()` and `test.Taint.sink()`. For Go, import `test/taint` and call `taint.Source()` and `taint.Sink()`.

`test rule run` always loads the built-in ruleset. Pass the project's `test-rules` directory and the custom rules under test with separate `--ruleset` flags. Add `--dataflow-models` and `--passthrough-models` if a rule needs them.

| Command | Description |
|---------|-------------|
| `opentaint test rule init <test-project>` | Create test projects for sink and source rules |
| `opentaint test rule run <test-project-model>` | Run rule tests on a compiled test project |
| `opentaint test rule reachability <rule-id> [<source-path>]` | Show why a rule does or does not fire on a project. `<rule-id>` takes the same forms as `--rule-id` of `scan` |

`test rule reachability` scans the project with one rule and writes a fact-reachability report, `debug-ifds-fact-reachability.sarif`, next to the SARIF report. It takes a source path or `--project-model`, and `--entry-points` to start the analysis from one method.

#### Model tests

```bash
opentaint test model init .opentaint/test-projects/my-model --language java \
  --dependency "io.projectreactor:reactor-core:3.8.5"
# Add the samples and list them in .opentaint/test-projects/my-model/rule-test.yaml.
opentaint compile .opentaint/test-projects/my-model -o .opentaint/test-compiled/my-model
opentaint test model run .opentaint/test-compiled/my-model \
  --dataflow-models .opentaint/dataflow/my-model
```

For Go, use `--language go` and Go module dependencies, such as `--dependency github.com/gin-gonic/gin@v1.10.0`.

A model test project has a fixed source and sink, the same as in a rule test project, and a harness rule, `model-rule.yaml`, that fires when taint flows from the source to the sink. A positive sample passes taint from the source to the sink through the modeled method or function. A negative sample does not. `test model run` applies the harness rule itself. Pass the models under test with `--dataflow-models` or `--passthrough-models`.

| Command | Description |
|---------|-------------|
| `opentaint test model init <test-project>` | Create a dataflow model test project |
| `opentaint test model run <test-project-model>` | Run dataflow model tests on a compiled test project |

| Flag | Description |
|------|-------------|
| `--language` | Language of the samples: `java` or `go` (required, `init` only) |
| `--dependency` | Library that the samples call, as `group:artifact:version` for Java or `module@version` for Go (repeatable, `init` only) |

`--language` and `--dependency` work the same in `test rule init`.

### opentaint compile

Use `compile` to save a Java, Kotlin, or Go project model for inspection, testing, or a later [model scan](#project-and-project-model-reports). This model is separate from the cache used by `opentaint scan .`.

```bash
opentaint compile .
opentaint scan --project-model .opentaint/project
```

The default output directory is `.opentaint/project` under the project root. It contains `project.yaml`, a build status report (`status.json`), and the files for each project. To compile again, choose a new `--output` directory.

| Flag | Description |
|------|-------------|
| `--output`, `-o` | Path to the new project model, which must not exist (default: `.opentaint/project` in the project) |
| `--dry-run` | Validate inputs and show what would run without compiling |
| `--log-file` | Path to the log file (default: a timestamped file in `~/.opentaint/logs`) |

### opentaint model

A dataflow model describes how taint moves through a library method or function. Use a separate model project to pin the versions of the libraries it models. Match these versions to the target application.

```bash
opentaint model init .opentaint/dataflow/my-batch --language java \
  --dependency "io.projectreactor:reactor-core:3.8.5"

# Write the @Approximate classes under src/main/java/, then apply them.
opentaint scan . --dataflow-models .opentaint/dataflow
```

Use `--dataflow-models` to pass one model project, compiled Java models, or a directory containing several of these.

- [Java](models/dataflow-models.md) — The generated Gradle project compiles against its own pinned dependencies, independently of the application being scanned. Scans and test runs rebuild the models when their sources, dependency versions, or compiler change. To compile separately, run `opentaint compile models <model-project>`. Pass the entire output directory (by default `<model-project>/.opentaint/build`) to `--dataflow-models`. A directory of `.class` files alone is insufficient.
- [Go](../model/go/dataflow/README.md) — Use `--language go` with Go module dependencies such as `--dependency github.com/gin-gonic/gin@v1.10.0`. Place each model package under the target package's import path in the generated `opentaint` module. The Go server loads these models from source.

An empty directory adds no models. A nonempty directory must contain valid models for `--dataflow-models` or YAML files for `--passthrough-models`. Paths may overlap. The CLI rejects conflicting copies of the same Java model class.

| Command | Description |
|---------|-------------|
| `opentaint model init <model-project>` | Create a dataflow model project |
| `opentaint compile models <model-project>` | Compile a Java dataflow model project |

| Flag | Description |
|------|-------------|
| `--language` | Language of the models: `java` or `go` (required, `init` only) |
| `--dependency` | Library that the models refer to, as `group:artifact:version` for Java or `module@version` for Go (repeatable, `init` only) |
| `--output`, `-o` | Path to the compiled models (default: `<model-project>/.opentaint/build`, `compile models` only) |

### opentaint summary

Use `--show-findings` to add individual findings to the scan summary. Filters apply to both the counts and the listing. `Rules executed` always shows the full count.

| Flag | Description |
|------|-------------|
| `--show-findings` | Show all findings |
| `--show-code-snippets` | Show code snippets for each finding |
| `--verbose-flow` | Show full code flow steps for each finding |
| `--path` | Show only findings whose file path matches this glob (`**` supported, repeatable) |
| `--severity` | Show only findings of this SARIF level: `error`, `warning`, `note`, `none` (repeatable) |
| `--rule-id` | Show only findings for this rule: full id, leaf name (after `:` or last `.`), or glob over the full id (repeatable) |
| `--partial-fingerprint` | Show findings whose partial fingerprint starts with this prefix (repeatable). Copy the fingerprint from the `--show-findings` listing. |
| `--partial-fingerprint-key` | partialFingerprints key matched by `--partial-fingerprint` (default `vulnerabilityWithTraceHash/v1`) |
| `--max-nesting-level` | Collapse code-flow steps deeper than this call-nesting level (`-1` = no cap). Best-effort: depth is derived from step kinds and method names, so flows lacking method info may over-collapse |
| `--group-by` | Group the `--show-findings` listing by `severity`, `rule-id`, or `file-path` (default `file-path`) |
| `--code-flow` | Render code flows: `all`, a 1-based index, or unset (first flow only). On multi-flow findings the listing also shows a `Code flows: <N>` field. |

Filters combine as OR within a dimension and AND across dimensions.

### opentaint project

Create a model from [precompiled classes or JARs](classes-and-jars-analysis.md) when you can't build the Java project from source.

```bash
opentaint project --output .opentaint/project --source-root /path/to/source \
  --classpath /path/to/app.jar --package com.example

opentaint scan --project-model .opentaint/project
```

| Flag | Description |
|------|-------------|
| `--output`, `-o` | New directory for the project model |
| `--source-root` | Project source directory |
| `--classpath` | Class directory or JAR of the project (repeatable) |
| `--package` | Package of the project's own code (repeatable) |
| `--dependency` | Library JAR the project depends on (optional, repeatable) |
| `--dry-run` | Check the inputs without creating the model (optional) |
| `--log-file` | Path to the log file (default: a timestamped file in `~/.opentaint/logs`) |

### opentaint pull

Downloads the analyzer, the autobuilder, the built-in ruleset, the Go server, and the Java runtime. The other commands download missing components on demand. Use `pull` to prepare a CI image in advance. Go scans still need a Go toolchain and access to any modules missing from the Go module cache.

### opentaint update

```bash
opentaint update          # update to the latest release
opentaint update 1.2.3    # update to a specific release
opentaint update --check  # only check for an update
```

`update` replaces the installed binary. For Homebrew and npm installations, it prints the package manager command to run instead. Downgrades are not supported. `--yes` skips the confirmation prompt.

### opentaint prune

Removes old component versions, cached project models, and logs from `~/.opentaint`.

```bash
opentaint prune            # old component versions and cached project models
opentaint prune --dry-run  # show what would be deleted
opentaint prune --all      # everything, including the logs and the installed components
```

Without flags, `prune` removes old versions of components and the Java runtime, along with cached project models. To select categories, use `--artifacts`, `--rules`, `--jdk`, `--models`, `--logs`, or `--install`. Use `--list-all` to show every path in each category. `--yes` skips the confirmation prompt.

## Model Caching

When `opentaint scan` compiles a project, the resulting project model is cached in `~/.opentaint/cache/`. The cache directory name is derived from the project path (e.g. `my-project-a1b2c3d4`).

Subsequent scans reuse the model automatically. The cache key depends on the project path. Source and dependency changes do not invalidate it, so run `opentaint scan --recompile` after a change. Also recompile once if an older cached model lacks the original module paths in its SARIF report.

```bash
# First scan: compiles and caches the model
opentaint scan /path/to/project

# Second scan: reuses the cached model (no compilation)
opentaint scan /path/to/project

# Force recompilation (e.g. after code changes)
opentaint scan --recompile /path/to/project
```

If another scan is actively compiling the same project, the scan aborts with an error instead of compiling concurrently. Multiple read-only scans against the same cached model can run in parallel.

To remove all cached models:

```bash
opentaint prune --models
```

## Exit Codes

`scan`, `test rule reachability`, and the test runs exit with these codes:

| Code | Meaning |
|------|---------|
| `0` | The scan finished without meeting a failure condition, or no tests failed (some or all may have been skipped) |
| `1` | The command failed, for example on an invalid input or a failed build |
| `2` | A scan met the failure condition set by `--error-on-findings` or `--error-on-severity`, or a test produced a false positive or false negative |
| `252` | The analyzer failed with an unhandled exception. The path of the analyzer log is printed |
| `253` | The analyzer ran out of memory. Increase `--max-memory` |
| `254` | The analysis timed out. Increase `--timeout` |
| `255` | The analyzer rejected the project model because of a configuration error |

## Global Options

These options apply to all commands:

- `--config string` — Path to configuration file
- `--java-version int` — Java version to compile projects with when no system Java is found (default: 21)
- `--quiet` / `-q` — Suppress interactive output (spinners, progress bars, JAR streaming)
- `--debug` / `-d` — Enable debug output (stream JAR subprocess output, show debug fields)
- `--color string` — Color mode (`auto`, `always`, `never`); defaults to `auto` (detects terminal)
- `--skip-verify` — Skip the SHA256 checksum verification of downloaded artifacts

For persistent configuration using files or environment variables, see the [Configuration](configuration.md) documentation.
