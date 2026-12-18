# Precompiled Classes and JARs Analysis


Use `opentaint project` to create a project model when you already have compiled Java classes or JARs. The model includes a `project.yaml` file that tells the analyzer where to find the sources, bytecode, and dependencies.

## File Structure

A project model groups one or more per-language projects under a top-level wrapper:

```yaml
javaProjects:
  - sourceRoot: java_0/sources
    relativePath: backend
    javaToolchain: java_0/toolchain/21
    modules:
      - moduleSourceRoot: java_0/sources
        packages:
          - com.example.app
        moduleClasses:
          - java_0/classes/c0_classes_0
    dependencies:
      - java_0/dependencies/example.jar
goProjects:
  - projectDir: go_0
    relativePath: services/api
    goToolchain: /usr/local/go
```

Empty lists and unset optional fields are omitted from the generated file (so a Java-only model has no `goProjects`, and vice versa).

## Field Descriptions

### Paths

The analyzer resolves relative file and directory paths from the directory containing `project.yaml`. The `projectRoot` field is optional. The portable models created by the CLI omit it.

The `relativePath` field on a Java or Go project records its original location under the scan root. A project at the root has `relativePath: .`. For example, the Go file `go_0/main.go` in the model above corresponds to `services/api/main.go` in the source tree. See [Project and project model reports](usage.md#project-and-project-model-reports).

### javaProjects
A multi-module Java build has one entry with several `modules`. Independent builds have separate entries.

#### Java project fields

- **sourceRoot** — Root directory for the project's sources. Supply it when the sources are available so SARIF can point to them.
- **javaToolchain** (optional): Path to the Java toolchain directory. If omitted, the system's default Java installation is used.
- **modules**: List of modules to analyze. The analyzer skips entries without modules.
  - **moduleSourceRoot** — Directory of the module's sources, when available.
  - **packages**: List of Java packages contained in this module
  - **moduleClasses** — Paths to the compiled classes or JAR files to analyze for this module.
- **dependencies** (optional): Array of paths to JAR files the project depends on (typically third-party libraries).

### goProjects (optional)
List of Go projects. Each entry describes one Go module.

#### Go project fields

- **projectDir** (required): The Go module directory (absolute or relative).
- **goToolchain** (required for analysis): Absolute path to the root of the Go installation (`GOROOT`), the directory that contains `bin/go`. `opentaint compile` records the Go installation found on `PATH`. The toolchain is not copied into the model, so compile and scan a Go project in the same environment (the same machine or the same container image) with `go` on `PATH`. A Go project without this field, or with a path that does not exist, is skipped during analysis.

### Legacy format

The analyzer also reads older Java models with `sourceRoot`, `javaToolchain`, `modules`, and `dependencies` at the top level, including models with nested `subProjects`. It accepts models without `relativePath`. If a cached model has lost the original subproject paths, run `opentaint scan --recompile` on the source tree to rebuild it.

## Creating project.yaml

### Automatic Creation (Recommended)

The `compile` command automatically creates `project.yaml` during compilation:

```bash
opentaint compile /path/to/java/project --output ./project-model
```

This generates a complete project model in an output directory with the correct `project.yaml` configuration.

### Manual Creation for Pre-compiled Projects

If you already have compiled classes or JARs, use the `project` command to create `project.yaml`:

```bash
opentaint project --output ./project-model --source-root /path/to/sources \
  --classpath /path/to/app.jar \
  --package com.example.app \
  --dependency /path/to/lib/commons-lang3.jar
```

#### Command Flags

- **--output**: New directory for the project model (required, must not exist)
- **--source-root**: Source root directory (required)
- **--classpath**: Classpath entries (classes or JAR files, required, can be specified multiple times)
- **--package**: Java packages (required, can be specified multiple times)
- **--dependency**: Project dependencies (JAR files, optional)

#### Path Resolution

`opentaint project` copies the sources, compiled classes or JARs, and dependencies into the output directory. You can move this directory as a unit. Each example below assumes that `./project-model` does not yet exist.

### Examples

#### Single Module Project

```bash
opentaint project --output ./project-model --source-root . \
  --classpath target/classes \
  --package com.example.myapp
```

#### Multi-Module Project with Dependencies

```bash
opentaint project --output ./project-model --source-root . \
  --dependency lib/spring-boot-starter-web-3.2.0.jar \
  --dependency lib/jackson-core-2.15.2.jar \
  --classpath module-core/target/classes \
  --classpath module-web/target/classes \
  --package com.example.core \
  --package com.example.web \
  --package com.example.controller
```

#### Using Pre-built JARs

```bash
opentaint project --output ./project-model --source-root src \
  --classpath dist/myapp.jar \
  --classpath dist/mylib.jar \
  --package com.example.service
```

## Usage with Scan Command

Once you have a `project.yaml` file, you can scan your project model directly:

```bash
opentaint scan --project-model ./project-model
```

This writes `./project-model/opentaint.sarif` with paths to the model's source copies. To get paths to the original source files, [scan the source project](usage.md#project-and-project-model-reports) when it can be built directly.

## Best Practices

1. **Keep the model directory intact** so the paths in `project.yaml` stay valid
2. **Include all relevant packages** in each module to ensure complete analysis
3. **Specify all dependencies** that your code references to avoid missing symbols

## Common Use Cases

### Maven Project
```bash
opentaint project --output ./project-model --source-root . \
  --classpath target/classes \
  --package com.example.app \
  --dependency ~/.m2/repository/org/springframework/spring-core/6.0.0/spring-core-6.0.0.jar
```

### Gradle Project
```bash
opentaint project --output ./project-model --source-root . \
  --classpath build/classes/java/main \
  --package com.example.app \
  --dependency build/libs/dependencies/guava-32.1.2-jre.jar
```

### Legacy Project with Multiple JARs
```bash
opentaint project --output ./project-model --source-root src \
  --classpath dist/app.jar \
  --classpath dist/utils.jar \
  --package com.legacy.app \
  --dependency lib/commons-io-2.11.0.jar
```
