# OpenTaint documentation

OpenTaint traces untrusted input through Java, Kotlin, and Go code. A finding shows where the data entered the application, which calls it passed through, and where it reached a sensitive operation.

## Installation

| Method | Command |
|--------|---------|
| Homebrew | `brew install --cask seqra/tap/opentaint` |
| npm | `npm install -g @seqra/opentaint` |
| Linux or macOS | `curl -fsSL https://opentaint.org/install.sh \| bash` |
| Windows PowerShell | `irm https://opentaint.org/install.ps1 \| iex` |

See [Installation](installation.md) for build requirements, Windows CMD, and downloads. The [Docker image](docker.md) includes the Java and Go toolchains.

## Usage

Run a scan from the repository root, then list the findings.

```bash
opentaint scan
opentaint summary .opentaint/results/report.sarif --show-findings
```

OpenTaint detects Maven and Gradle builds and Go modules. It caches the compiled project model. After changing sources or dependencies, run `opentaint scan --recompile`.

- [Usage and CLI reference](usage.md) — Scan a project, filter findings, and set exit codes for CI.
- [Configuration](configuration.md) — Set scan options in YAML or environment variables.
- [Docker](docker.md) — Run scans in a container and keep reports on the host.
- [Project models](project-model.md) — Inspect `project.yaml`, check build results, and move a saved model.
- [Precompiled classes and JARs](classes-and-jars-analysis.md) — Scan Java bytecode when you can't rebuild the project.
- [Spring Boot endpoints](spring-boot-endpoints.md) — Find the HTTP routes associated with a finding in SARIF.

## CI/CD integration

Use the [GitHub Action](https://github.com/seqra/opentaint/tree/main/github) or [GitLab CI template](https://github.com/seqra/opentaint/tree/main/gitlab) to scan the checked-out sources and publish a SARIF report.

## Writing rules

Start with [Writing high-quality rules](rules/writing-rules.md) for examples and a testing workflow. The [built-in rules](../rules/) include Java and Go test cases.

- [AST patterns](rules/ast-patterns.md) — Match expressions and bind values in Java and Go.
- [Pattern clauses, taint rules, and joins](rules/rule-pattern-clauses.md) — Combine patterns, describe data flows, and reuse rule components.
- [The `$*VAR` operator](rules/star-operator.md) — Include nested fields when matching tainted values.
- [Rule metadata and lifecycle](rules/rule-metadata.md) — Set IDs, messages, severity, tags, and options.

## Modeling dependencies

- [Pass-through models](models/passthrough-models.md) — Describe how a library copies data between arguments, fields, and return values in YAML.
- [Java dataflow models](models/dataflow-models.md) — Model callbacks, streams, futures, and coroutines in Java.
- [Go dataflow models](../model/go/dataflow/README.md) — Model library callbacks in Go.
- [Testing models](usage.md#model-tests) — Check how a model affects a flow.

## Help

See [Troubleshooting](troubleshooting.md) or the [FAQ](faq.md). Ask a question on [Discord](https://discord.gg/6BXDfbP4p9) or [report an issue](https://github.com/seqra/opentaint/issues).
