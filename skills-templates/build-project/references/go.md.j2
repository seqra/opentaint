# build-project — Go specific instructions

## Workflow

### 2. Identify the build

- `go.mod` → a Go module. The autobuilder takes every directory with a `go.mod` under the project root as one Go project, except hidden directories and a module nested inside another module's directory
- `go` must be on PATH: without it `opentaint compile` stops on Go-only sources and skips the Go code of a mixed project

### 4. Autobuilder

The autobuilder copies each module to `go_<N>/`. The scanner needs `go` on PATH and access to dependencies of the project and the built-in models. Check the build in each module directory before compiling the model.

```bash
go mod download
go build ./...
```

Fix what fails, then re-run `opentaint compile`.

### 5. Manual build + `opentaint project`

Use the autobuilder for Go. If the build still fails, follow step 7.

### 6. Verify

Check `goProjects` in `project.yaml`. For each built module verify `goToolchain`, `projectDir`, and the corresponding `go.mod`. A mixed repository also has `javaProjects`.
