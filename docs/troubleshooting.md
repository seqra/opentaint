# Troubleshooting

## Build Issues

### Go Module Doesn't Load

Run `go build ./...` in the directory containing `go.mod`. If the project uses cgo, check that the C compiler and native libraries are installed.

- If downloads fail, check access to your Go module proxy. The built-in models may need additional modules or a newer Go toolchain.
- If `opentaint health --go-server` reports a missing server, run `opentaint pull`.
- If you moved your Go installation, rebuild the cached model with `opentaint scan --recompile`. For a saved model, run `opentaint compile` again.

### Java or Kotlin Project Doesn't Compile

Check that `mvn compile` or `gradle build` succeeds with the JDK your project needs. For a project that uses JDK 21, set `JAVA_HOME` before scanning.

```bash
export JAVA_HOME=/path/to/jdk-21
opentaint scan --recompile .
```

## Missing OpenTaint components

Run `opentaint health` to see which files the CLI uses. Use `opentaint health --rules` to print the built-in ruleset path, downloading the rules if needed. Run `opentaint pull` to download all missing components.

Bundled components are next to the executable. Depending on how you installed OpenTaint, the CLI can also use `~/.opentaint/install/` or the versioned downloads in `~/.opentaint/`.

## Memory and Performance

Increase the analyzer heap if the scan runs out of memory, or extend the timeout if analysis stops early.

```bash
opentaint scan --max-memory 16G .
opentaint scan --timeout 20m .
```

To reuse these settings, save them in a [configuration file](configuration.md) and pass it with `--config`.

## Model Cache

- **Stale results** — Run `opentaint scan --recompile` after changing sources or dependencies.
- **Compilation already in progress** — Wait for the other scan of this project to finish.
- **Clear all cached models** — Run `opentaint prune --models`.

## No rules to run

Check **Rule Loading** for unknown IDs, exclusions, or rules filtered out by severity. If no rules remain, the scan exits with code 1 and leaves no SARIF report. Any previous report at the output path is removed.

## Logs and Debugging

Run `opentaint scan --debug` for verbose output. The scan summary shows the log path under `~/.opentaint/logs/`. Use `--log-file` to move the text log.

Rule and pass-through model diagnostics stay in the default log directory. The CLI prints their paths on loading problems or with `--debug`.

| Report | Scan | Test run, next to `test-result.json` |
|--------|------|-------------------------------------|
| Rules | `rule-load-report-*.json` | `rule-load-report.json` |
| Pass-through models, when used | `passthrough-load-report-*.json` | `passthrough-load-report.json` |
