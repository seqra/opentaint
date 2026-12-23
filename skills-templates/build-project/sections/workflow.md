### 1. Reset the output

Delete any existing `.opentaint/project` first, so files from an old model can't bleed into the new one

### 2. Identify the build

Determine how the project builds — its build tool, or whether it ships pre-compiled artifacts

### 3. Enable all modules

Re-enable every module the project disables so their code lands in the model, then build with them included. Enabling a disabled module is a config edit, not a source change, so the model still represents the current commit. If a specific module cannot be made to compile after reasonable effort, exclude only that one. Report which modules were enabled and which (if any) were excluded.

### 4. Autobuilder — the primary path

```bash
opentaint compile <project-root> -o .opentaint/project
```

Set the build toolchain the project needs first. Use this path almost always.

Feedback loop: a failure here is almost always a fixable build problem, not grounds to leave this path — and the autobuilder's wrapper message is terse, so don't judge fixability from it. Reproduce the project's own build directly to surface the real error, fix it, then re-run `opentaint compile` with a fresh output directory.

### 5. Manual build + `opentaint project` — last resort

Only use this path if the language reference supports it and the autobuilder cannot build the project. Build the artifacts by hand, then create the model from them with `opentaint project`, restricting analysis to project code. Take the scope roots from what the code actually declares.

### 6. Verify

`.opentaint/project/project.yaml` exists, non-empty, and its module/scope entries cover every root the project's own code declares. For a multi-module project, confirm the expected module count is present. Check `.opentaint/project/status.json` for skipped or failed builds when present.

Resolve file paths in `project.yaml` against `.opentaint/project`. Each project's `relativePath` gives its original directory under the scan root.

### 7. Escalate

When the build won't converge after ~3 fixes → report non-convergence and leave the build stage pending, for the orchestrator to intervene.
