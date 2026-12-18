# Configuration

OpenTaint can be configured through a configuration file or environment variables. Command-line flags always take precedence over configuration file settings and environment variables.

## Configuration File

Create a YAML configuration file and specify it with the `--config` flag:

```bash
opentaint scan --config /path/to/config.yaml /path/to/project
```

A config file that cannot be read stops the command with an error.

### Example Configuration

```yaml
# Scan settings
scan:
  timeout: 15m
  max_memory: 16G
  code_flow_limit: 0

# Output (terminal-side controls)
output:
  debug: false   # true streams JAR output to stderr and shows debug-only fields
  color: auto    # auto, always, never
  quiet: false   # suppress spinners, progress bars, JAR streaming

# Java runtime settings
java:
  version: 17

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

The per-run log file (`~/.opentaint/logs/<slug-hash>/<timestamp>.log`) always
captures full JAR subprocess output regardless of these flags. They control
only what is shown on the terminal.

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

All configuration options can also be set via environment variables with the `OPENTAINT_` prefix. Use underscores to separate nested keys:

```bash
export OPENTAINT_SCAN_TIMEOUT=30m
export OPENTAINT_SCAN_MAX_MEMORY=16G
export OPENTAINT_OUTPUT_DEBUG=true
export OPENTAINT_OUTPUT_COLOR=always
export OPENTAINT_OUTPUT_QUIET=false
export OPENTAINT_JAVA_VERSION=17

opentaint scan /path/to/project
```

## Priority Order

Configuration values are resolved in this order (highest to lowest priority):

1. Command-line flags
2. Environment variables
3. Configuration file
4. Default values

## Persistent Configuration

For persistent settings, create a configuration file at `~/.opentaint/config.yaml`:

```yaml
scan:
  max_memory: 16G
  timeout: 20m
```

Then use it with every scan:

```bash
opentaint scan --config ~/.opentaint/config.yaml /path/to/project
```
