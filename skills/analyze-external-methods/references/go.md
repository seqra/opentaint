# analyze-external-methods — Go

## Workflow

### 1. Classify propagation

The analyzer reads bodies only in the project's own packages: a call into the standard library or a dependency is opaque, and it drops taint unless a model covers it. A plan member names the callee as the analyzer does — `import/path.Function`, `(import/path.Type).Method` or `(*import/path.Type).Method`, a call through an interface by the interface method (`(io.Reader).Read`), a built-in by its name (`len`) — and its `signature` is `args:<count>`, the arguments without the receiver.

Read the callee's source: `go list -m -json <module>`, run in a project module (`.opentaint/project/go_<N>`), prints a dependency's source directory, and the standard library is under `$(go env GOROOT)/src`. `go doc -src <import/path>.<Name>` (a method: `<import/path>.<Type>.<Method>`) prints one declaration with its body. An interface method has no body: judge it by its contract and the implementations the project uses.

passthrough examples — the data is copied from one position to another:
- string, byte, and encoding helpers that return a transformed copy of their input
- a writer that stores its argument in the receiver (a buffer, a builder, a request or message being assembled) and the getter that returns it
- an external key-value store — a `Set` paired with a `Get` carries the value across the round trip; model both ends

dataflow examples — the data moves through a function value or a goroutine:
- a callee that invokes a callback with the data or runs a closure: `(*sync.Once).Do`, `(*errgroup.Group).Go`, a handler or hook registration that the library calls later
- a hand-off through a channel inside the library

skipped examples — the callee carries the data nowhere:
- predicates and measures — `len`, `strings.Contains`, `bytes.Equal`, `errors.Is`
- conversions that collapse the data — `strconv.Atoi`, a one-way hash

### 2. Classify sinks (deep run only)

A Go `signature` carries only the arity, so name the dangerous argument in the sink's `note`. `dependencies` is the module and its version from `go.mod`, `module/path@version`.
