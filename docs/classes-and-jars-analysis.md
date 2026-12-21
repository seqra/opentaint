# Precompiled Classes and JARs Analysis

OpenTaint supports analyzing precompiled Java classes and JARs when the build environment is unavailable or you only have the bytecode. Use [`opentaint project`](usage.md#opentaint-project) to create a [project model](project-model.md) from these files.

## Scan a JAR

Pass the application JAR to `--classpath` and each library it depends on to `--dependency`.

```bash
opentaint project --output .opentaint/project --source-root src \
  --classpath dist/myapp.jar \
  --package com.example.app \
  --dependency lib/example.jar

opentaint scan --project-model .opentaint/project
```

The scan writes `.opentaint/project/opentaint.sarif`. [Paths in the report](usage.md#project-and-project-model-reports) point to the source files copied into the model.

## Scan compiled classes

```bash
# Maven
opentaint project --output .opentaint/project --source-root src/main/java \
  --classpath target/classes \
  --package com.example.app

opentaint scan --project-model .opentaint/project
```

```bash
# Gradle
opentaint project --output .opentaint/project --source-root src/main/java \
  --classpath build/classes/java/main \
  --package com.example.app

opentaint scan --project-model .opentaint/project
```

For multiple modules, repeat `--classpath` and include each package you want to analyze.

```bash
opentaint project --output .opentaint/project --source-root . \
  --classpath module-core/target/classes \
  --classpath module-web/target/classes \
  --package com.example.core \
  --package com.example.web

opentaint scan --project-model .opentaint/project
```

## `opentaint project` flags

| Flag | Description |
|------|-------------|
| `--output`, `-o` | New directory for `project.yaml` |
| `--source-root` | Project source directory |
| `--classpath` | Directory of compiled classes or an application JAR (repeatable) |
| `--package` | Package prefix to analyze, including subpackages (repeatable) |
| `--dependency` | Library JAR (optional, repeatable) |
