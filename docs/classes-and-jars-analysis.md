# Precompiled Classes and JARs Analysis

If you can't rebuild a Java project, use [`opentaint project`](usage.md#opentaint-project) to create a model from its compiled classes or JARs.

## Scan a JAR

Pass the application JAR to `--classpath` and each library it depends on to `--dependency`.

```bash
opentaint project --output .opentaint/project --source-root src \
  --classpath dist/myapp.jar \
  --package com.example.app \
  --dependency lib/example.jar

opentaint scan --project-model .opentaint/project
```

The scan writes `.opentaint/project/opentaint.sarif`. [Paths in the report](usage.md#project-and-project-model-reports) point to the source files copied into the model.

## Scan compiled classes

For a single module, use `--classpath target/classes` (Maven) or `--classpath build/classes/java/main` (Gradle) in place of the JAR.

For multiple modules, repeat `--classpath` and include each package you want to analyze.

```bash
opentaint project --output .opentaint/project --source-root . \
  --classpath module-core/target/classes \
  --classpath module-web/target/classes \
  --package com.example.core \
  --package com.example.web

opentaint scan --project-model .opentaint/project
```

## `opentaint project` flags

| Flag | Description |
|------|-------------|
| `--output`, `-o` | New directory for `project.yaml` |
| `--source-root` | Source directory to copy into the model. If you only have bytecode, create an empty directory and pass its path. |
| `--classpath` | Directory of compiled classes or an application JAR (repeatable) |
| `--package` | Package prefix to analyze, including subpackages (repeatable) |
| `--dependency` | Library JAR (optional, repeatable) |

## Project model fields

Both `opentaint project` and [`opentaint compile`](usage.md#opentaint-compile) write `project.yaml` and omit empty lists. This example shows a Java build in `backend` and a Go module in `services/api`.

```yaml
javaProjects:
  - sourceRoot: java_0/sources
    relativePath: backend
    javaToolchain: java_0/toolchain/21.0.2-open
    modules:
      - moduleSourceRoot: java_0/sources
        moduleClasses:
          - java_0/classes/c0_classes_0
goProjects:
  - projectDir: go_0
    relativePath: services/api
    goToolchain: /usr/local/go
```

Paths to files in the model are relative to the directory containing `project.yaml`. In both lists, `relativePath` records the project's original directory under the scan root (`.` for the root itself). For example, `go_0/main.go` came from `services/api/main.go`.

### Java project fields

Each entry in `javaProjects` describes one Java or Kotlin build.

- `sourceRoot` — Directory containing the project's sources.
- `javaToolchain` (optional) — Java installation copied into the model. Defaults to the analyzer's Java runtime.
- `modules` — One entry per module in the build.
  - `moduleSourceRoot` — Directory containing the module's sources.
  - `moduleClasses` — Class directories or JARs to analyze.
  - `packages` (optional) — Package prefixes to analyze. If omitted, all classes in `moduleClasses` are included.
- `dependencies` (optional) — Library JARs used by the build.

### Go project fields

Each entry in `goProjects` describes one Go module.

- `projectDir` — Directory containing the module's `go.mod` and sources.
- `goToolchain` — Absolute path to the Go installation (`GOROOT`). OpenTaint skips the module if this directory is missing.
