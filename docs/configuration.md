# Configuration

## Configuration File

Pass a YAML file with `--config`.

```bash
opentaint scan --config config.yaml .
```

### Example Configuration

```yaml
# Scan settings
scan:
  timeout: 15m
  max_memory: 16G
  code_flow_limit: 0

# Terminal output
output:
  debug: false   # true streams JAR output to stderr and shows debug-only fields
  color: auto    # auto, always, never
  quiet: false   # suppress spinners, progress bars, JAR streaming

# Java version for builds
java:
  version: 21

# Which rules the analyzer runs
rules:
  only: []      # include all rules by default
  exclude: []   # skip rules by ID
```

### Available Options

| Setting | Description | Default |
|---------|-------------|---------|
| `scan.timeout` | Analysis timeout duration | `15m` |
| `scan.max_memory` | Maximum memory for analyzer (e.g., `8G`, `1024m`) | `8G` |
| `scan.code_flow_limit` | Maximum code flows per finding | `0` (unlimited) |
| `output.debug` | Enable debug output (stream JAR subprocess output, show debug fields) | `false` |
| `output.color` | Color mode: `auto`, `always`, `never` | `auto` |
| `output.quiet` | Suppress interactive console output (spinners, progress bars, JAR streaming) | `false` |
| `java.version` | Java version to compile projects with when no system Java is found | `21` |
| `rules.only` | Run only the rules with these IDs | all rules |
| `rules.exclude` | Skip the rules with these IDs | none |

The `output` settings affect the terminal. The [scan log](troubleshooting.md#logs-and-debugging) still captures the full analyzer output.

### Selecting rules

Use `rules.only` to choose rules for a scan. Leave it empty to include all rules in the active rulesets. OpenTaint then skips rules listed in `rules.exclude`.

Each entry must be an exact full ID or a dotted ID as shown in the default SARIF report. For example, both `go/security/sql-injection.yaml:sql-injection` and `go.security.sql-injection` select the same rule.

```yaml
rules:
  only:
    - go.security.sql-injection
    - go.security.path-traversal
```

The `--rule-id` flag overrides `rules.only`. The `--exclude-rule-id` flag overrides `rules.exclude`. Repeating a flag supplies multiple IDs. Check the Rule Loading section of the scan output for unknown IDs or rules skipped by the severity filter.

## Environment Variables

Prefix the setting with `OPENTAINT_` and replace dots with underscores. Separate rule IDs with commas.

```bash
export OPENTAINT_SCAN_TIMEOUT=30m
export OPENTAINT_SCAN_MAX_MEMORY=16G
export OPENTAINT_OUTPUT_DEBUG=true
export OPENTAINT_OUTPUT_COLOR=always
export OPENTAINT_OUTPUT_QUIET=false
export OPENTAINT_JAVA_VERSION=21
export OPENTAINT_RULES_ONLY=go.security.sql-injection,go.security.path-traversal

opentaint scan /path/to/project
```

## Priority Order

Configuration values are resolved in this order (highest to lowest priority):

1. Command-line flags
2. Environment variables
3. Configuration file
4. Default values
