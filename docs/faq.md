# Frequently asked questions

## Scanning a project

**What is taint analysis?**

Taint analysis follows data from an untrusted source to an operation where it could cause harm. For example, a report might show how a search term from an HTTP request becomes part of a SQL query.

**What is OpenTaint?**

OpenTaint is an open source taint analysis engine. It applies rules and library models across a codebase. You can turn a finding from a review into a rule and check for the same problem on every scan.

**How do I use OpenTaint in CI?**

The [GitHub Action](https://github.com/seqra/opentaint/tree/main/github) and [GitLab CI template](https://github.com/seqra/opentaint/tree/main/gitlab) produce SARIF reports. To [fail a CI job on findings](usage.md#fail-a-ci-job-on-findings), run the CLI with `--error-on-findings` or `--error-on-severity`.

**Can I reproduce a CI scan locally?**

Yes. Check out the same revision and use the same CLI version, rules, models, and scan options. Run `opentaint scan --recompile` to rebuild from the current sources.

**What can OpenTaint detect?**

The built-in rules cover more than 20 vulnerability classes, including SQL injection, cross-site scripting, server-side request forgery, path traversal, and command injection. See the [Java and Kotlin](../rules/ruleset/java/security/) and [Go](../rules/ruleset/go/security/) rules.

**What are AST patterns?**

[AST patterns](rules/ast-patterns.md) describe the structure of code. A rule can use them to identify where data enters an application, which operations consume it, and which checks make it safe. The analyzer follows the data between those points, even across function calls.

## Working with AI agents

**Why use rules alongside an LLM review?**

An agent can spot a project-specific problem during a review. A [rule](rules/writing-rules.md) captures the pattern so subsequent scans can check every change without repeating the review or spending more tokens.

**Do I need an AI agent to run a scan?**

No. The CLI runs with the built-in rules and models. You can also write your own or use the [agent skills](../skills/).

**Can OpenTaint check AI-generated code?**

Yes. The same rules apply to every change, regardless of who wrote it.

**How can I keep security reviews from turning into a backlog?**

When the same issue recurs, add a rule and a regression test. If the analyzer loses track of data inside a library, add a [dependency model](README.md#modeling-dependencies). Future scans can then check those paths automatically.

## Languages and frameworks

**Which languages does OpenTaint support?**

Java, Kotlin, and Go. One scan can cover multiple Maven or Gradle builds and Go modules in the same repository.

**Do I need Go if the release includes the Go server?**

Yes. The server uses the local [Go toolchain](installation.md#prerequisites) to load packages. The [Docker image](docker.md) includes both.

**How does OpenTaint analyze Spring applications?**

OpenTaint can connect a finding to a [Spring controller and HTTP route](spring-boot-endpoints.md). It models asynchronous flows through Reactor, WebFlux, and Kotlin coroutines. It can also follow data saved through JPA in one request and read back in another.

## Other tools and licensing

**How does OpenTaint compare with Semgrep?**

Both use code patterns to describe what to look for. OpenTaint's open source engine can follow a value across methods, endpoints, and persistence layers.

**How does OpenTaint compare with CodeQL?**

Both can follow data through function calls. CodeQL uses QL queries. OpenTaint uses YAML rules with code patterns and separate models for library behavior.

**Is OpenTaint free for private and commercial projects?**

Yes. The engine is licensed under [Apache 2.0](../LICENSE.md). The [CLI](../cli/LICENSE), [GitHub Action](../github/LICENSE), [GitLab template](../gitlab/LICENSE), and [rules](../rules/LICENSE) use the MIT license.

**Can I reuse Semgrep rules?**

OpenTaint supports a subset of Semgrep syntax and adds features such as [taint joins](rules/rule-pattern-clauses.md#explicit-references-and-tags). A metavariable can track a value across calls, so [test migrated rules](usage.md#rule-tests) against both positive and negative samples.

Ask other questions on [Discord](https://discord.gg/6BXDfbP4p9).
