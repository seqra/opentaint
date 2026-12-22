# create-test-project — Go model test project

Language reference for a `dataflow` type, keyed to the body's steps.

## Workflow

### 1. Scaffold the project

The scaffold creates the `test` module with the `test/taint` markers, `model-rule.yaml`, and `rule-test.yaml`. Use the same dependency versions as the app and the model.

```bash
opentaint test model init .opentaint/test-projects/<name> --language go \
  --dependency github.com/acme/library@v1.2.3
```

For a local dependency, use `go mod edit -replace <module>=<absolute-dir>` in the generated module.

### 2. Write the samples

Write one sample per callable in the batch's `dataflow` bucket. Each entry records its `args:<count>` signature; look at how the project calls it to shape the sample and pick the receiver type. A sample is an exported function in `package test` at the module root, in an ordinary `.go` file. It routes `taint.Source()` through the modeled callable into `taint.Sink(...)`, which takes a `string`: convert the tainted string to the type the callable takes, and read the value back as a string.

Mark each callable's test-project status (per Tracking): `done` once its sample is in the project. If no sample can be written for a callable, exclude it, mark it `failed`, and note it in the summary.

```go
package test

import (
	"github.com/acme/library/text"

	"test/taint"
)

func TaintReachesSink() {
	tainted := taint.Source()
	taint.Sink(text.Transform(tainted)) // the modeled callable
}

// negative: taint stored in one field must not surface from another
func TaintStaysInItsField() {
	var user text.User
	user.SetName(taint.Source())
	taint.Sink(user.Email())
}
```

Write a negative sample only when the modeled callable stores its input in an object: the analyzer is field-sensitive, so a field-precise model keeps a different field clean, and the negative is what forces that precision. When the callable hands the data to a callback, put the sink inside the callback: `text.Each(values, func(v string) { taint.Sink(v) })`.

List each sample as `test.<Function>` under the existing rule in `rule-test.yaml`.

```yaml
tests:
  - rule-id: model-rule.yaml#model-rule
    positive:
      - test.TaintReachesSink
    negative:
      - test.TaintStaysInItsField
```

The receiver type of the call fixes the dropped callable's name, and the model targets that name: a call off an interface-typed value (`var r io.Reader`) is `(io.Reader).Read`, off a concrete one `(*bytes.Buffer).Read` — mirror the real call.

### 3. Compile to the model

Run in the directory containing the samples. The autobuilder only copies the Go sources.

```bash
go mod tidy && go build ./...
```
