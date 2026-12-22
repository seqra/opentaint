### 1. Reset the output

Delete any existing `.opentaint/project` first, so files from an old model can't bleed into the new one

### 2. Identify the build

Determine how the project builds — its build tool, or whether it ships pre-compiled artifacts

### 3. Check the build scope

Use the project's default build unless `build-hints` specifies other modules or profiles. Report any requested modules missing from the build.

### 4. Autobuilder — the primary path

```bash
opentaint compile <project-root> -o .opentaint/project
```

For JVM projects, the autobuilder runs the project's build and resolves the dependencies. For Go, it records the toolchain and copies the modules. The analyzer loads the Go packages during the scan. Configure the toolchain for each language first.

If a build fails, check `.opentaint/project/status.json` and the compile log. Reproduce the failing build, fix it, and retry with a fresh output directory.

### 5. Manual JVM build with `opentaint project`

For a JVM project that the autobuilder cannot build, compile the artifacts by hand and use `opentaint project` with the package roots declared in the sources.

### 6. Verify

Check `.opentaint/project/project.yaml` for the expected Go projects and Java modules. A successful build can skip individual projects. Check `status.json` for failures and report any gaps in coverage.

Resolve `projectDir`, `sourceRoot`, and dependency paths against `.opentaint/project`. Each project's `relativePath` gives its original directory under the scan root.

### 7. Escalate

When the build won't converge after ~3 fixes → report non-convergence and leave the build stage pending, for the orchestrator to intervene.
