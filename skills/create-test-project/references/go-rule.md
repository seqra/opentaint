# create-test-project — Go rule test project

Language reference for a `rule-source` / `rule-sink` type, keyed to the body's steps. The fixed counterpart is always the generic `taint` marker, never a real source/sink, so the sample exercises only the rule under test.

## Workflow

### 1. Scaffold the project

Scaffold only the requested side. Each sub-project is a Go module named `test`, with the `test/taint` markers, `test-rules/`, and `rule-test.yaml`. Pass each dependency at the version in the app's `go.mod`.

```bash
# source side
opentaint test rule init .opentaint/test-projects/<name> --language go --sources-only \
  --dependency github.com/gin-gonic/gin@v1.10.0
# sink side
opentaint test rule init .opentaint/test-projects/<name> --language go --sinks-only \
  --dependency github.com/jmoiron/sqlx@v1.4.0
```

For a local dependency, use `go mod edit -replace <module>=<absolute-dir>` in the generated module.

### 2. Write the samples

Each unit entry records the callable's `args:<count>` signature; shape a faithful call from how the project uses it. Write the samples as exported functions in `package test` at the sub-project's module root, in ordinary `.go` files:

- positive sample — a minimal flow that must flag, with no extra hops:
  - **sink** under test → `t := taint.Source(); pkg.TheSink(t)` — `Source()` returns a `string`, convert it to the sink argument's type when it differs
  - **source** under test → `v := pkg.TheSource(); taint.Sink(v)` — `Sink` takes `any`, so any type fits
  One positive per new sink (in `sinks/`) and per new source (in `sources/`)
- negative sample — the safe (sanitized or parameterized) variant of the same, which must not flag. Keep it realistic, not stripped to constants

A method source or sink needs a receiver: take it as a sample parameter (`func Positive(r *http.Request)`), the analyzer starts from every sample function.

```go
package test

import (
	"database/sql"

	"test/taint"
)

// sinks/ sub-project — a SQL sink fed by the generic marker source
func Vulnerable(db *sql.DB) {
	input := taint.Source()
	db.Query("SELECT * FROM users WHERE id = " + input)
}

func Safe(db *sql.DB) {
	input := taint.Source()
	db.Query("SELECT * FROM users WHERE id = ?", input)
}
```

Register samples as `test.<Function>` in the sub-project's `rule-test.yaml`. The `rule-id` combines the path relative to `test-rules/` with the short ID.

- source side — `go/security/<name>-sources.yaml#<name>-sources`
- sink side — `go/security/<name>-sinks.yaml#<name>-sinks`

```yaml
tests:
  - rule-id: go/security/database-sql-sinks.yaml#database-sql-sinks
    positive:
      - test.Vulnerable
    negative:
      - test.Safe
```

### 3. Compile to the model

Run in the directory containing the samples. The autobuilder only copies the Go sources.

```bash
go mod tidy && go build ./...
```
