---
name: run-scan
description: Scan an OpenTaint project model and collect the SARIF report. Use for scans and rescans of a compiled project.
license: Apache-2.0
metadata:
  author: opentaint
  version: "0.3.0"
---

# Skill: Run Scan

Run an OpenTaint scan over the project model and collect its findings

## Inputs

Provided by the caller, fall back to the default value when omitted. Ask back only when a required input is missing and has no sensible default

- `project-root` (optional) — root of the target project. Opentaint keeps all analysis artifacts under the fixed `<project-root>/.opentaint/` directory, so every `.opentaint/...` path below resolves there. Default: current directory
- `rule-ids` (optional) — rule IDs to restrict the scan to
- `max-memory` (optional) — a `--max-memory` value to run scan with. Default: unset (engine default `8G`)

## Workflow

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

## Output

Short and concise report of what was done

### Artifacts:

All three sit next to the report under `.opentaint/results/`:

- `.opentaint/results/report.sarif` — findings with code-flow traces
- `.opentaint/results/dropped-external-methods.yaml` — external methods where dataflow facts were killed for lack of a model
- `.opentaint/results/approximated-external-methods.yaml` — external methods already modeled

### Summary:

- finding count, and dropped-vs-modeled external-method counts
- whether memory was bumped to 16G
- if the scan failed at config-load on a malformed model: the engine error and the offending file under `.opentaint/pass-through` or `.opentaint/dataflow` (located from the error), so it can be fixed and rescanned — this is not an out-of-memory failure and 16G won't help
- if no SARIF came out even at 16G: that the scan is left failed, with the setup used (full scan command with ruleset, model dirs, model)

## Constraints

- Never hand-edit the project model to change scan results — this skill only reads it. If the model is wrong, rebuild it at the model stage rather than patching `project.yaml` or anything under it
