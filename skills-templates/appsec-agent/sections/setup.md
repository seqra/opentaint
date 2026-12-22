### 1. Confirm the toolchain

Confirm `opentaint` is on PATH with `opentaint -v`. If it's missing, don't proceed silently — tell the user and offer the install command for their platform, run an install only on explicit confirmation:

- macOS / Linux, in order: `brew install --cask seqra/tap/opentaint` · `npm install -g @seqra/opentaint`
- Windows: `npm install -g @seqra/opentaint`

After installing, run `opentaint health`. Check `uv --version` before running the bundled scripts.

### 2. Confirm agent nesting

This workflow requires two subagent levels: MAIN → stage orchestrator → leaf. Confirm the harness permits depth 2 before starting; otherwise ask the user to enable it.

### 3. Determine the language

Use `java` for Maven or Gradle projects (including Kotlin) and `go` for Go modules (`go.mod`). For Go, confirm `go version` works. Record the target language at bootstrap and pass it to the language-specific skills.

### 4. Choose the workflow

Ask the user for both levels together:

1. Scan level — `lite` · `normal` · `deep`
   - lite — build + scan (expected, when there are already existing artifacts)
   - normal — build + scan + custom models
   - deep — build + scan + custom models + custom rules
   - recommend by what's on disk: a cold start (no `.opentaint` artifacts) → deep; a prior run's artifacts already present → lite
2. Triage level — `static` · `dynamic`
   - static — classify findings from the model, no running app
   - dynamic — static + PoC per confirmed TP. This launches a few test services on the user's machine (local instances and ports), torn down at the end of the run. Make that clear in the option

### 5. Bootstrap

Seed the run state and the working tree with the chosen levels and language:

```bash
uv run <skill-dir>/scripts/generate.py init --scan-level <lite|normal|deep> --triage-level <static|dynamic> --language <java|go>
```

It writes `state.yaml`, seeds `history.yaml`, creates the `.opentaint/` tree, and generates `tracking/rules/tags.yaml`. A fresh tree inventories builtin lib tags, a resumed tree refreshes from builtin + `.opentaint/rules`. Use `generate.py tags` only to recover that registry explicitly.
