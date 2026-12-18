# create-test-project — Go rule test project

Language reference for a `rule-source` / `rule-sink` type, keyed to the body's steps. The fixed counterpart is always the generic `taint` marker, never a real source/sink, so the sample exercises only the rule under test.

## Workflow

### 1. Scaffold the project

`rule-source` → `opentaint test rule init <project> --language go --sources-only`; `rule-sink` → `--sinks-only`. Each scaffolds that one sub-project under `.opentaint/test-projects/<name>` as a Go module with module path `test`: the `test/taint` package (the generic `taint.Source()` / `taint.Sink()`), the generic marker lib rules in its `test-rules/`, and an empty `rule-test.yaml`. You are handed one side per invocation, build only that side. Pass each module from the unit's `dependencies` as a `--dependency`, taking its exact version from the app's `go.mod` verbatim — pseudo-versions included — not a guess:

```bash
# source side
opentaint test rule init .opentaint/test-projects/<name> --language go --sources-only \
  --dependency github.com/gin-gonic/gin@v1.10.0
# sink side
opentaint test rule init .opentaint/test-projects/<name> --language go --sinks-only \
  --dependency github.com/jmoiron/sqlx@v1.4.0
```

When the app replaces a module with a local directory, add the same replacement with `go mod edit -replace <module>=<dir>`.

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

Register the verdicts in the scaffolded `rule-test.yaml` of the sub-project (`sinks/rule-test.yaml` or `sources/rule-test.yaml`), under the sub-project's test-join `rule-id`: `go/security/<name>-sinks.yaml#<name>-sinks` for sink samples, `<name>-sources` for source samples (`<name>` = the package-kebab). The `<path>#<id>` is the rule path relative to the test-rules root plus its short id, not the full `--rule-id` used by `opentaint scan`. List each sample as `test.<Function>` (a name that matches no function of the build, such as a typo or a `_test.go` file, fails the whole run with exit 252):

```yaml
tests:
  - rule-id: go/security/database-sql-sinks.yaml#database-sql-sinks
    positive:
      - test.Vulnerable
    negative:
      - test.Safe
```

### 3. Compile to the model

The autobuilder copies a Go project without building it, so build the samples first, in the sub-project, and fix what fails:

```bash
go mod tidy && go build ./...
```
