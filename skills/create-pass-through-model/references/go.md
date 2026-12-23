# create-pass-through-model — Go

## Workflow

### 1. Read the callee's source

`go list -m -json <module>`, run in a project module (`.opentaint/project/go_<N>`), prints a dependency's source directory; the standard library is under `$(go env GOROOT)/src`. `go doc -src <import/path>.<Name>` (a method: `<import/path>.<Type>.<Method>`) prints one declaration with its body.

### 2. Write the config

Each file opens with a `language: go` header line above `passThrough:`. Each entry contains `function` and `copy`. Extra keys such as `signature`, `overrides`, or `condition` cause the loader to skip the entry and report a diagnostic.

Function matching — `function` is a map:
- `package` — the import path
- `name` — the function or method name
- `receiver: false` for a function; `receiver: true` plus `type: <Type>` for a method: the bare name of the type that declares it, as the plan member shows it (a method promoted from an embedded type is declared on that type). One entry covers a value and a pointer receiver, and `type: '*T'` matches nothing

A plan member `(*github.com/acme/lib.Store).Get` is `{ package: github.com/acme/lib, type: Store, name: Get, receiver: true }`. An entry doesn't apply to a call through an interface: when the plan names `(import/path.Reader).Read`, model the interface method, `type: Reader`.

Positions — `this`, `arg(0)`, `arg(1)`, …, `result`, and `result(N)` for each result of a multi-result function: plain `result` misses a `(T, error)` return.

Access-path modifiers (list form `[<base>, <modifier>, …]`, element 0 the base):
- `[*]` — a slice, array, or map element
- `.<import/path>.<Type>#<field>` — a struct field, or a virtual slot both a writer and its reader name identically; the short `.Type#field` matches nothing

#### Patterns

Direct copy, a two-result function:
```yaml
language: go
passThrough:
- function:
    package: github.com/acme/lib
    name: Decode
    receiver: false
  copy:
  - from: arg(0)
    to: result(0)
```

Writer and reader sharing a virtual slot:
```yaml
language: go
passThrough:
- function:
    package: github.com/acme/lib
    type: Store
    name: Set
    receiver: true
  copy:
  - from: arg(1)
    to:
    - this
    - .github.com/acme/lib.Store#value
- function:
    package: github.com/acme/lib
    type: Store
    name: Get
    receiver: true
  copy:
  - from:
    - this
    - .github.com/acme/lib.Store#value
    to: result(0)
```

Element of a returned slice:
```yaml
language: go
passThrough:
- function:
    package: github.com/acme/lib
    name: Split
    receiver: false
  copy:
  - from: arg(0)
    to:
    - result
    - '[*]'
```

### 3. Common mistakes to check

- `package`, `type`, or `name` doesn't match the plan member, or `receiver` is wrong
- `result` on a multi-result function, where `result(N)` is needed
- a writer and its reader name different slots, or a slot without the full import path

## Output

Whole-file form — every function in one top-level `passThrough` list, the file named for the package (`github-com-acme-lib.yaml`).
