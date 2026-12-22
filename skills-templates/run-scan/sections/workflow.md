### 1. Run the scan

Scan the model built by `build-project` from the project root. Omit `--ruleset .opentaint/rules` if that directory is missing.

```bash
opentaint scan --project-model .opentaint/project \
  -o .opentaint/results/report.sarif \
  --ruleset builtin --ruleset .opentaint/rules \
  --track-external-methods
```

Resolve report paths against the run's `%SRCROOT%`, the model directory. For example, `go_0/main.go` points to `.opentaint/project/go_0/main.go`.

- `--rule-id <id>` — restrict the scan to a full ID (`<path>.yaml:<id>`) or a Semgrep-style ID. Repeat for multiple rules
- `--passthrough-models .opentaint/pass-through` — load custom passThrough configs when present
- `--dataflow-models .opentaint/dataflow` — load custom dataflow models when present

Pass each model directory once. The scanner walks its subdirectories.

The scan is long — run it in the background and wait for it to finish. Leave `--timeout` at the engine default (900s); the CLI ends the analysis itself and writes whatever SARIF it has.

### 2. Retry once on out-of-memory

Use the supplied `max-memory` or the default `8G`. If the scan runs out of memory at 8G, retry once with `--max-memory 16G` even if the first attempt wrote a partial report.

### 3. Collect the report, or escalate

Keep a partial report after a timeout or an out-of-memory failure at 16G. If a model fails to load, report the offending file and the error. If there is no SARIF, report the command and failure per Output.
