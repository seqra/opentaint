# build-project — Java / JVM specific instructions

## Workflow

### 2. Identify the build

- `build.gradle` / `build.gradle.kts` → Gradle
- `pom.xml` → Maven
- a JAR or class directory with no buildable sources → classpath mode (step 5)

### 4. Autobuilder

Set `JAVA_HOME` to the JDK the build needs before running `opentaint compile`: the `build-hints` JDK if the orchestrator supplied one, else the version the project declares

If the autobuilder fails, reproduce the build with the project's wrapper when available.

```bash
./gradlew build -x test     # Gradle
./mvnw package -DskipTests  # Maven
```

Fix the build, then re-run `opentaint compile`.

### 5. Manual build + `opentaint project`

Build the artifacts by hand, then model them. Always pass `--package` to restrict analysis to project code. One `--package` per declared root, and cover all of them, since an omitted root is dropped from the model.

```bash
opentaint project \
  --output .opentaint/project \
  --source-root <project-root> \
  --classpath <app.jar> \
  --package <root.one> --package <root.two>
```

Repeat `--classpath` for additional JARs or class directories. Use `--dependency` for library JARs.

### 6. Verify

For every entry in `javaProjects`, check the package and module roots and the JARs listed under `dependencies`. In a portable model each project has a separate `java_<N>/` directory. A Maven or Gradle build can contain several modules.

## Constraints

- The build JDK (via `JAVA_HOME`) is separate from the analyzer runtime (Java 21+) — never point the analyzer at the build JDK
- If building by hand pass `--package` on every `opentaint project` invocation; scope roots come from declared packages

## Build state field

`build_jdk` — record the JDK version used for `JAVA_HOME` so later builds can reuse it.
