# Configuration

You can configure OpenTaint in three ways, listed in order of precedence (highest first).

1. Command-line flags
2. Environment variables
3. YAML file passed with `--config`

Each example runs the same scan with two Go rules and a limit of three code flows per finding.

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
| `skip-verify` | `--skip-verify` | Skip checksum verification of downloaded components | `false` |

## Selecting rules

Use a full rule ID such as `go/security/sql-injection.yaml:sql-injection` or its Semgrep-style ID, `go.security.sql-injection`. If several rules share a Semgrep-style ID, use the full ID to select just one.

Leave `rules.only` empty to include all rules in the active rulesets. OpenTaint applies `rules.exclude` after selection. Repeat `--rule-id` or `--exclude-rule-id` to replace the corresponding list for one scan.

Use `--ruleset` on the command line to load custom rule files or directories.
