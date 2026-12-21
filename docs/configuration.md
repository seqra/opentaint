# Configuration

Configure OpenTaint with command-line flags, environment variables, or a YAML file. For each setting, flags take precedence over environment variables, which take precedence over YAML. OpenTaint uses the default for any setting you omit.

The examples below run the same scan with two Go rules and a limit of three code flows per finding.

## Command-line flags

```bash
opentaint scan . \
  --timeout 30m --max-memory 16G --code-flow-limit 3 \
  --quiet --color never --java-version 21 \
  --rule-id go.security.sql-injection \
  --rule-id go.security.path-traversal
```

## Configuration file

Save the settings in `config.yaml`.

```yaml
scan:
  timeout: 30m
  max_memory: 16G
  code_flow_limit: 3

output:
  debug: false
  color: never
  quiet: true

java:
  version: 21

rules:
  only:
    - go.security.sql-injection
    - go.security.path-traversal
  exclude: []
```

```bash
opentaint scan --config config.yaml .
```

## Environment variables

Use the `OPENTAINT_` prefix, replace dots with underscores, and separate rule IDs with commas.

```bash
export OPENTAINT_SCAN_TIMEOUT=30m
export OPENTAINT_SCAN_MAX_MEMORY=16G
export OPENTAINT_SCAN_CODE_FLOW_LIMIT=3
export OPENTAINT_OUTPUT_QUIET=true
export OPENTAINT_OUTPUT_COLOR=never
export OPENTAINT_JAVA_VERSION=21
export OPENTAINT_RULES_ONLY=go.security.sql-injection,go.security.path-traversal

opentaint scan .
```

## Available options

| Setting | Flag | Description | Default |
|---------|------|-------------|---------|
| `scan.timeout` | `--timeout` | Analysis timeout | `15m` |
| `scan.max_memory` | `--max-memory` | Maximum analyzer heap size | `8G` |
| `scan.code_flow_limit` | `--code-flow-limit` | Maximum code flows per finding | `0` (unlimited) |
| `output.debug` | `--debug` | Stream analyzer output and show debug details | `false` |
| `output.color` | `--color` | Terminal colors (`auto`, `always`, or `never`) | `auto` |
| `output.quiet` | `--quiet` | Hide progress indicators and analyzer output | `false` |
| `java.version` | `--java-version` | Java version for builds when no system Java is available | `21` |
| `rules.only` | `--rule-id` | Run only the listed rules | all rules |
| `rules.exclude` | `--exclude-rule-id` | Skip the listed rules | none |

The `output` settings affect the terminal. The [scan log](troubleshooting.md#logs-and-debugging) still captures the full analyzer output.

## Selecting rules

Use a full ID such as `go/security/sql-injection.yaml:sql-injection` or the dotted ID from the default SARIF report, `go.security.sql-injection`.

Leave `rules.only` empty to include all rules in the active rulesets. OpenTaint applies `rules.exclude` after selection. Repeat `--rule-id` or `--exclude-rule-id` to replace the corresponding list for one scan.

Use [`--ruleset`](usage.md#rule-selection) to load custom rule files or directories.
