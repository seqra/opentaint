# Precompiled Classes and JARs Analysis

If you can't rebuild a Java project, use [`opentaint project`](usage.md#opentaint-project) to create a [project model](project-model.md) from its compiled classes or JARs.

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

For a single module, use `--classpath target/classes` (Maven) or `--classpath build/classes/java/main` (Gradle) in place of the JAR.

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
| `--source-root` | Source directory to copy into the model. If you only have bytecode, create an empty directory and pass its path. |
| `--classpath` | Directory of compiled classes or an application JAR (repeatable) |
| `--package` | Package prefix to analyze, including subpackages (repeatable) |
| `--dependency` | Library JAR (optional, repeatable) |
