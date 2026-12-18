# discover-attack-surface — Go

## Workflow

### 1. Inspect the assigned members

- Each plan member is `{ method, signature }` — the callee as the analyzer names it (`import/path.Function`, `(import/path.Type).Method`, `(*import/path.Type).Method`; a call through an interface is named by the interface method) and its `args:<count>` arity, the receiver excluded. Copy both into the source tracking unit
- `go list -m -json <module>`, run in a project module (`.opentaint/project/go_<N>`), prints a dependency's source directory; the standard library is under `$(go env GOROOT)/src`. `go doc -src <import/path>.<Name>` (a method: `<import/path>.<Type>.<Method>`) prints one declaration with its body

### 3. Write the source units

- `dependencies` is the module and its version from `go.mod`, `module/path@version` (e.g. `github.com/gin-gonic/gin@v1.10.0`)

## Constraints

- For a Go project the analyzer starts from every function and method with a body in the project's own packages, exported or not; closures are not entry points
