# discover-attack-surface — Java / JVM

## Workflow

### 1. Inspect the assigned members

- Each plan member is `{ method, signature }` — an `owner.Class#method` ref and its JVM descriptor, copy both into the source tracking unit
- Confirm the class lives in the resolved jar under `.opentaint/project/java_<N>/dependencies` with `unzip -l <jar> | grep <class-as-path>` — this locates it but lists only class paths, not signatures. Read a method's signatures with `javap -p -s -classpath <jar> <fully.qualified.Class>`; for readable source prefer the source jar or a decompiler

### 3. Write the source units

- `dependencies` is the package's Maven GAV, `group:artifact:version` (e.g. `io.vertx:vertx-core:4.5.26`)

## Constraints

- For a generic Java project the analyzer treats every public or protected method of a public class as an entry point
