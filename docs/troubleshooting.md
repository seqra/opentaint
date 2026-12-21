# Troubleshooting

## Build Issues

### Go Module Doesn't Load

Run these checks in the directory containing `go.mod`.

```bash
go version
go env GOROOT
go list ./...
opentaint health --go-server
```

The first three commands check the Go toolchain and the project packages. The last checks whether OpenTaint can find the Go server. If the server is missing, run `opentaint pull`. For dependency errors, check access to the Go module proxy. Built-in dataflow models also have Go dependencies.

A saved Go project model records the toolchain path. After changing the installation path, run `opentaint scan --recompile` on the source project, or use `opentaint compile` to create a new model.

### Java or Kotlin Project Doesn't Compile

- Check that all project dependencies are available in your local environment
- Ensure your `JAVA_HOME` is set to a compatible Java version for your project
- Verify your project builds successfully with `mvn compile` or `gradle build`

### Missing Java Dependencies or Complex Build

For projects with complex build configurations, use precompiled JARs instead:

```bash
# Create a project model from compiled artifacts
opentaint project --output ./project-model --source-root /path/to/source \
  --classpath target/myapp.jar --package com.example

# Scan the project model
opentaint scan --project-model ./project-model
```

## Dependency Download Issues

### Downloading Missing Components

To download missing OpenTaint components, run the following command.

```bash
opentaint pull
```

### Download Location

Downloaded dependencies are stored in `~/.opentaint/install/`:
- `~/.opentaint/install/lib/opentaint-project-analyzer.jar` — Security analyzer
- `~/.opentaint/install/lib/opentaint-project-auto-builder.jar` — Project compilation tools
- `~/.opentaint/install/lib/rules/` — Security rules
- `~/.opentaint/install/lib/go-ssa-server_<os>_<arch>` — Go server (with `.exe` on Windows)
- `~/.opentaint/install/jre/` — Java runtime

For bundled installations (Homebrew, `opentaint-full` archives), artifacts are stored next to the binary. The `~/.opentaint/` root directory is used as a fallback cache with versioned filenames (e.g. `~/.opentaint/analyzer_<version>.jar`).

## Java Runtime Issues

### Wrong Java Version for Your Project

If compilation fails due to Java version mismatch, set `JAVA_HOME` to match your project's requirements:

```bash
export JAVA_HOME=/path/to/java-17
opentaint scan /path/to/project
```

## Memory and Performance

### Out of Memory During Analysis

For large projects, increase the analyzer memory:

```bash
opentaint scan --max-memory 16G /path/to/project
```

### Analysis Timeout

For complex projects that take longer to analyze:

```bash
opentaint scan --timeout 20m /path/to/project
```

### Persistent Memory Settings

Save these settings in a [configuration file](configuration.md) and pass its path with `--config`.

```yaml
scan:
  max_memory: 16G
  timeout: 20m
```

## Model Cache

### Stale Cached Model

If you've changed your project's source code and want to re-analyze, force recompilation:

```bash
opentaint scan --recompile /path/to/project
```

### "Compilation already in progress" Error

This means another `opentaint scan` is currently compiling the same project. Wait for it to finish, or scan a different model directly:

```bash
opentaint scan --project-model /path/to/model
```

### Clearing the Model Cache

To remove all cached project models (stored in `~/.opentaint/cache/`):

```bash
opentaint prune --models
```

## No rules to run

If rule selection leaves no rules to run, `scan` exits with code 1. It removes the previous SARIF file at the output path before starting the analyzer, so no report remains in this case. Check **Rule Loading** for unknown IDs, exclusions, or rules filtered out by severity.

## Logs and Debugging

### Enable Verbose Logging

```bash
opentaint scan --debug /path/to/project
```

### Common Log Locations

The scan summary shows the log path. By default, logs are grouped by project or model directory under `~/.opentaint/logs/`. Use `--log-file` to choose another path.

For details on loading rules and pass-through models, see `rule-load-report-*.json` and, when applicable, `passthrough-load-report-*.json` in the default log directory. The scan shows their paths when it reports loading problems or when you use `--debug`. Changing `--log-file` only moves the text log.

Test runs write `rule-load-report.json` and, when applicable, `passthrough-load-report.json` alongside `test-result.json`.
