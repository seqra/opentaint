# OpenTaint security rules

[![GitHub release](https://img.shields.io/github/v/tag/seqra/opentaint?filter=rules/v*&label=rules)](https://github.com/seqra/opentaint/releases)

This directory contains OpenTaint's built-in rules for Java, Kotlin, and Go, along with the samples used to test them.

To run a subset of the built-in rules or add your own, see [Rule selection](../docs/usage.md#rule-selection). To write a rule, start with [Writing high-quality rules](../docs/rules/writing-rules.md).

## Repository structure

| Language | Detection rules | Shared components | Test samples | Expected results |
|----------|-----------------|-------------------|--------------|------------------|
| Java and Kotlin | [java/security](ruleset/java/security/) | [java/lib](ruleset/java/lib/) | [Java samples](test/src/main/java/security/) | [rule-test.yaml](test/rule-test.yaml) |
| Go | [go/security](ruleset/go/security/) | [go/lib](ruleset/go/lib/) | [Go samples](test/go/security/) | [rule-test.yaml](test/go/rule-test.yaml) |

Files in `security/` group rules by vulnerability class. Before adding a source, sink, or propagator, check `lib/` for a component you can reuse. Library rules have `options.lib: true` and do not run on their own.

## Contributing a rule

1. Add the rule under `ruleset/java/security/` or `ruleset/go/security/`. Use a stable ID and describe the finding and its remediation in the [rule metadata](../docs/rules/rule-metadata.md).
2. Add samples where the rule should fire (`positive`) and where it should stay silent (`negative`). List them in the matching `rule-test.yaml`. The `rule-id` combines the file path relative to `ruleset/` and the rule ID with `#`, for example `go/security/sql-injection.yaml#sql-injection`.
3. [Run the rule tests](../docs/rules/writing-rules.md#validation-workflow) and check that the intended samples ran.
4. From the repository root, run the coverage check.

```bash
cd rules/test
./gradlew :checkRulesCoverage
```

[RuleCoverageCheck](test/src/main/java/rules/RuleCoverageCheck.java) checks the rule files and looks for a test entry for every enabled, non-library rule. It does not execute the samples.

## Updating existing rules

For custom Spring controller sources and return sinks, and for Go sinks, check whether you rely on taint in nested fields. Use the [whole-object operator](../docs/rules/star-operator.md) to include those fields explicitly.

## License

The rules use the [MIT License](LICENSE). The [core analysis engine](../core/) uses the [Apache 2.0 License](../LICENSE.md).
