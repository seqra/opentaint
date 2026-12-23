# create-rule — Go

Language reference for authoring Go source/sink library rules, keyed to the body's steps. Bind every tainted value to `$UNTRUSTED` so the joins connect on one name.

## Workflow

### 1. Check existing coverage

Built-in Go lib rules live under `go/lib/`, their joins under `go/security/`; project rules use the same layout under `.opentaint/rules/go/`. Search by the package name the patterns use (the import path's last element) and the function or method name, then confirm the receiver type and the focused argument.

### 2. Author the library rules

Go does not support a nested AST `pattern` in `metavariable-pattern`. For syntax and examples, see [Go AST patterns](https://github.com/seqra/opentaint/blob/main/docs/rules/ast-patterns.md#go-ast-pattern-specialization) and [pattern clauses](https://github.com/seqra/opentaint/blob/main/docs/rules/rule-pattern-clauses.md).

Go lib rules are `mode: taint` rules. Guard each with `pattern-inside: import "<import/path>"`: the pattern then names the package by that import, and an unguarded `lib.F` matches any package named `lib`. Match a method by its declared receiver type — `($R : *http.Request).FormValue($K)` for a pointer receiver, `($H : http.Header).Get($K)` for a value one.

Custom source library rule (`.opentaint/rules/go/lib/acme-web-request.yaml`):

```yaml
rules:
  - id: acme-web-request
    options:
      lib: true
    tags:
      - http-untrusted-data-source
    severity: NOTE
    message: Untrusted request input
    languages:
      - go
    mode: taint
    pattern-sources:
      - label: "$UNTRUSTED"
        patterns:
          - pattern-inside: |
              import "github.com/acme/web"
              ...
          - pattern-either:
              - pattern: "($C : *web.Context).Query($K)"
              - pattern: "($C : *web.Context).Body"
```

A Go source is a call result, a field read, or an out-parameter the call fills; a function parameter can't be a source. An out-parameter is focused and starred, since the call fills the value's fields. Keep `label: "$UNTRUSTED"` in every Go source rule: without it a join can't connect to the source and is skipped.

Out-parameter source:

```yaml
    pattern-sources:
      - label: "$UNTRUSTED"
        patterns:
          - pattern-inside: |
              import "github.com/acme/codec"
              ...
          - pattern: "codec.Decode($DATA, $*UNTRUSTED)"
          - focus-metavariable: $UNTRUSTED
```

Custom sink library rule (`.opentaint/rules/go/lib/acme-runner-exec.yaml`):

```yaml
rules:
  - id: acme-runner-exec
    options:
      lib: true
    tags:
      - command-injection-sink
    severity: NOTE
    message: Untrusted data reaches a command runner
    languages:
      - go
    mode: taint
    pattern-sinks:
      - patterns:
          - pattern-inside: |
              import "github.com/acme/runner"
              ...
          - pattern-either:
              - pattern: "runner.Run($UNTRUSTED)"
              - pattern: "($P : *runner.Pool).Exec($CTX, ..., $*UNTRUSTED, ...)"
          - focus-metavariable: $UNTRUSTED
```

A variadic parameter is one slice argument: match it with `..., $*UNTRUSTED, ...`. A pattern with a fixed argument after the variadic position (`exec.Command("sh", "-c", $X)`) never matches.

### 3. Write the test joins

The join goes in the test project's `test-rules/go/security/`, named `<unit>-sinks` / `<unit>-sources` so the samples' `rule-test.yaml` `rule-id` resolves (`<unit>` = the package-kebab):

- `sinks` side → `<unit>-sinks`: ref the generic source + every sink `rule_id` selected for the unit, wiring `src.$UNTRUSTED -> <sink>.$UNTRUSTED` for each
- `sources` side → `<unit>-sources`: ref every source `rule_id` selected for the unit + the generic sink, wiring `<source>.$UNTRUSTED -> sink.$VALUE` for each

```yaml
rules:
  - id: <unit>-sinks
    severity: ERROR
    message: Tainted value reaches a sink under test
    metadata:
      cwe:
        - CWE-000
      short-description: test join for the package's sinks
    languages:
      - go
    mode: join
    join:
      refs:
        - rule: go/lib/test/generic-source.yaml#generic-taint-source
          as: src
        - rule: go/lib/acme-runner-exec.yaml#acme-runner-exec
          as: sink
      on:
        - 'src.$UNTRUSTED -> sink.$UNTRUSTED'
```

The sources side refs `go/lib/test/generic-sink.yaml#generic-taint-sink`. The marker rules resolve from the sub-project's `test-rules` root, a selected lib ref from either the built-in ruleset or `.opentaint/rules`, both loaded by `test rule run`.

### 4. Test until success

The concrete operators per verdict:

- `falseNegative` → check the import guard, the receiver type and its `*`, and the variadic form; broaden `pattern-either`
- `falsePositive` → add `pattern-not`, `pattern-sanitizers`, or `metavariable-regex`
- `skipped` / `disabled` → fix the sample's `rule-test.yaml` `rule-id`/entrypoint, or enable the rule

## Constraints

- Custom library rules go under `.opentaint/rules/go/lib/`
- A Go sink is a call argument: `return $X`, global-variable, and field-read sinks aren't supported
- Don't unpack or grep the analyzer JAR or the go-ssa-server binary
