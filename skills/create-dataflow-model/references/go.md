# create-dataflow-model — Go

The Go procedure, keyed to the body's steps.

## Workflow

### 1. Find the callee's source

The batch names each callable as the analyzer does — `import/path.Function`, `(import/path.Type).Method` or `(*import/path.Type).Method` — with its `args:<count>` arity, the receiver excluded. `go list -m -json <module>`, run in a project module (`.opentaint/project/go_<N>`), prints a dependency's source directory; the standard library is under `$(go env GOROOT)/src`.

### 2. Write the model source

Scaffold the model module with the same `--dependency` pins as the batch's test project (`.opentaint/test-projects/<batch>/go.mod`):

```bash
opentaint model init .opentaint/dataflow/<batch> --language go \
  --dependency github.com/acme/library@v1.2.3
```

The scaffold's `go.mod` declares `module opentaint`. Put the model of a package under its import path — `github.com/acme/library/text` goes to `.opentaint/dataflow/<batch>/github.com/acme/library/text/` — and keep the target's package name. Model the exact callable from the batch: its name, its receiver as the target declares it (value or pointer), type parameters, parameters, and results. A model function replaces the target body at every call; callables you don't model keep their own. A method needs a local receiver type that lists only the fields the bodies use, with the target's names and types. Use other target types through their original imports. Never leave a body empty or return a constant where the target propagates its input.

```go
package text

// taint on the input flows to the result
func Transform(value string) string {
	return value
}

// taint stored by Append flows out of String
type Builder struct {
	buf string
}

func (b *Builder) Append(value string) *Builder {
	b.buf += value
	return b
}

func (b *Builder) String() string {
	return b.buf
}

// taint on the input flows to the callback
func Each(values []string, fn func(string)) {
	for _, value := range values {
		fn(value)
	}
}
```

### 3. Test against the test project

Run `test model run` over the compiled test project applying this batch's models, and iterate the models until the samples pass:

```bash
opentaint test model run .opentaint/test-compiled/<batch> \
  -o .opentaint/test-results/<batch> \
  --dataflow-models .opentaint/dataflow/<batch>
```

Go models load from source, there is no `compile models` step. A model that doesn't type-check fails the run with exit 252, and the log names the error (`Go model does not compile: <file>:<line>: …`). Read the result with the bundled script:

```bash
uv run <skill-dir>/scripts/check-test-result.py <batch>
```

Fix by the verdict it reports:

- still `falseNegative` → the package path, receiver, or signature doesn't match the dropped callable (a pointer-receiver model of a value method is ignored silently), or the body doesn't route the data to the result or argument the sample reads
- `falsePositive` (a negative sample fired) → the model is over-broad: it taints a read it shouldn't, e.g. a field it wasn't stored under. Narrow the propagation until the negative stays non-firing while the positive passes

## Constraints

- A target package is modeled in one model module only: a second module for the same package fails every scan (exit 252, `Go package "<pkg>" is modeled more than once`). When an earlier batch already models the package (`.opentaint/dataflow/<other-batch>/<import/path>/`), add the callable there and test with that module. A package the built-in models cover (the error names it) can't be modeled again — use a passThrough
- A model overrides a passThrough for the same callable
- Don't unpack or grep the analyzer JAR or the go-ssa-server binary for built-in models — go through the CLI
