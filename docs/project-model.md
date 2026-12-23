# Project models

A project model contains the files OpenTaint needs to scan a project without rebuilding it. Use [`opentaint compile`](usage.md#opentaint-compile) to create one from source or [`opentaint project`](classes-and-jars-analysis.md) to start from compiled Java classes or JARs.

## Directory layout

This example shows a repository with a Maven project in `backend` and a Go module in `services/api` before and after `opentaint compile .`.

### Source project

```text
repo/
├── backend/
│   ├── pom.xml
│   └── src/main/java/com/example/app/App.java
└── services/api/
    ├── go.mod
    └── main.go
```

### Project model

OpenTaint copies the Java project into `java_0/sources/` and the Go module directly into `go_0/`.

```text
.opentaint/project/
├── project.yaml
├── status.json
├── java_0/
│   ├── sources/
│   │   ├── pom.xml
│   │   └── src/main/java/com/example/app/App.java
│   ├── classes/
│   ├── dependencies/
│   └── toolchain/
└── go_0/
    ├── go.mod
    └── main.go
```

## `project.yaml`

OpenTaint lists each Java or Kotlin build under `javaProjects` and each Go module under `goProjects`. Empty lists are omitted.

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

Paths within the model are relative to the directory containing `project.yaml`. In both lists, `relativePath` records the original directory under the scan root (`.` for the root itself).

### `javaProjects`

| Field | Description |
|-------|-------------|
| `sourceRoot` | Directory containing the project's sources |
| `javaToolchain` (optional) | Java installation copied into the model. Defaults to the analyzer's Java runtime. |
| `modules` | One entry per module in the build |
| `modules[].moduleSourceRoot` | Directory containing the module's sources |
| `modules[].moduleClasses` | Class directories or JARs to analyze |
| `modules[].packages` (optional) | Package prefixes to analyze. If omitted, all classes in `moduleClasses` are included. |
| `dependencies` (optional) | Library JARs used by the build |

### `goProjects`

| Field | Description |
|-------|-------------|
| `projectDir` | Directory containing the module's `go.mod` and sources |
| `goToolchain` | Absolute path to the Go installation (`GOROOT`) |

## `status.json`

OpenTaint can produce a model even if some projects fail to build. Check the `projects` list in `status.json` for the original project paths and build results.

- A successful entry records the `toolchain` used. For precompiled classes, this can be `null`.
- A failed entry lists the build attempts under `errors`. Check the `causes` for each attempt.

After fixing a failed build, compile into a new output directory.
