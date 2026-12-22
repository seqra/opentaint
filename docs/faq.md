# Frequently asked questions

## Scanning a project

**What is taint analysis?**

Taint analysis follows data from an untrusted source to an operation where it could cause harm. For example, a report might show how a search term from an HTTP request becomes part of a SQL query.

**What is OpenTaint?**

OpenTaint is an open source taint analysis engine. It applies rules and library models across a codebase. You can turn a finding from a review into a rule and check for the same problem on every scan.

**How does OpenTaint work in CI/CD?**

OpenTaint can check pull requests and builds before release. It produces SARIF reports for use in your pipeline. See [CI/CD integration](usage.md#cicd-integration).

**Can I run the same checks locally and in CI?**

Yes. The CLI uses the same engine, rules, and models as the CI integrations. You can inspect the data flows locally and verify a fix before pushing it.

**What can OpenTaint detect?**

The built-in rules cover more than 20 vulnerability classes, including SQL injection, cross-site scripting, server-side request forgery, path traversal, and command injection. You can add rules for patterns specific to your application.

**What are AST-pattern rules?**

These rules use code patterns to describe untrusted inputs, sensitive operations, and sanitizers. OpenTaint traces how data moves between them across function calls and object fields.

Learn more about [AST patterns](rules/ast-patterns.md).

## Working with AI agents

**Why use rules alongside an LLM review?**

An agent can spot a project-specific problem during a review. A rule captures the pattern so subsequent scans can check every change without repeating the review or spending more tokens.

**Do I need an AI agent to run a scan?**

No. The CLI runs with the built-in rules and models. An agent can help you write additional checks for your application.

**Can OpenTaint check AI-generated code?**

Yes. The same rules apply to every change, regardless of who wrote it.

**How does application security become technical debt?**

When code changes faster than teams can review it, unchecked paths and unresolved issues accumulate. Capturing what reviewers learn in rules and models lets future scans check for recurring problems.

## Languages and frameworks

**Which languages and frameworks does OpenTaint support?**

OpenTaint supports Java, Kotlin, and Go, with built-in support for Spring Boot, Spring MVC, and Spring Data.

**How does OpenTaint analyze Spring applications?**

OpenTaint can connect a finding to a Spring controller and HTTP route. It models asynchronous flows through Reactor, WebFlux, and Kotlin coroutines. It can also follow data saved through JPA in one request and read back in another.

## Other tools and licensing

**How does OpenTaint compare with Semgrep?**

Both use code patterns to describe what to look for. OpenTaint's open source engine can follow a value across methods, endpoints, and persistence layers.

**How does OpenTaint compare with CodeQL?**

Both can follow data through function calls. CodeQL uses QL queries. OpenTaint uses YAML rules with code patterns and separate models for library behavior.

**Is OpenTaint free for private and commercial projects?**

Yes. The engine is licensed under Apache 2.0. The CLI, CI integrations, and rules use the MIT license.

**Can I reuse Semgrep rules?**

OpenTaint supports a subset of Semgrep syntax and adds features such as taint joins. Because OpenTaint tracks values across calls, the same rule can produce different findings.

Ask other questions on [Discord](https://discord.gg/6BXDfbP4p9).
