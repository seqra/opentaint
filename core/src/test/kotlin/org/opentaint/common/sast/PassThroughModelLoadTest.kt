package org.opentaint.common.sast

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import org.opentaint.common.sast.rules.PassThroughModelLoadReport
import org.opentaint.common.sast.rules.PassThroughModelLoadReport.File
import org.opentaint.common.sast.rules.PassThroughModels
import org.opentaint.common.sast.rules.loadPassThroughModels
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.UnknownName
import org.opentaint.dataflow.configuration.go.serialized.GoConfigurationLoader
import org.opentaint.dataflow.configuration.jvm.serialized.JavaConfigurationLoader
import org.opentaint.go.sast.project.GoProjectAnalysisOptions
import org.opentaint.jvm.sast.project.ProjectAnalysisOptions
import org.opentaint.project.GoProject
import org.opentaint.project.JavaProject
import org.opentaint.project.Project
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals

class PassThroughModelLoadTest {
    private val tmp: Path = Files.createTempDirectory("pass-through-model-load-test")
    private val reportFile = tmp.resolve("report.json")
    private val javaLoader = JavaConfigurationLoader()
    private val goLoader = GoConfigurationLoader()

    private val javaModels = """
        language: java
        passThrough:
        - function: com.foo.Wrapper#wrap
          copy:
          - from: arg(0)
            to: result
        - function: com.foo.Wrapper#unwrap
          condition: true
          copy:
          - from: this
            to: result
    """.trimIndent()

    private val goModels = """
        language: go
        passThrough:
        - function:
            package: github.com/acme/lib
            type: Store
            name: Get
            receiver: true
          copy:
          - from: this
            to: result(0)
        - function:
            name: Decode
          copy:
          - from: arg(0)
            to: result
        - function:
            package: github.com/acme/lib
            name: Split
    """.trimIndent()

    private fun file(name: String, text: String): Path = tmp.resolve(name).also { it.writeText(text) }

    private fun load(vararg files: Path, languages: Set<String> = setOf("java")): PassThroughModels =
        CommonAnalysisOptions(customApproximationConfig = files.toList(), passthroughApproximationLoadReport = reportFile)
            .loadPassThroughModels(listOf(javaLoader, goLoader), languages)

    private fun report(): List<File> =
        Json.decodeFromString<PassThroughModelLoadReport>(reportFile.readText()).files
            .onEach { file ->
                file.errors.forEach { assertMessageForm(it, isWarning = false) }
                file.warnings.forEach { assertMessageForm(it, isWarning = true) }
            }

    private fun loadOne(text: String, languages: Set<String> = setOf("java")): File {
        load(file("model.yaml", text), languages = languages)
        return report().single()
    }

    private val modelPath: String get() = tmp.resolve("model.yaml").toAbsolutePath().toString()

    private fun File.errors(vararg problems: LoadProblem) = copy(errors = problems.toList())
    private fun File.warnings(vararg problems: LoadProblem) = copy(warnings = problems.toList())

    @Test
    fun `valid file is loaded beside a broken one and reports the number of its models`() {
        val good = file("good.yaml", javaModels)
        val models = load(file("broken.yaml", "language: java\npassThrough: 5\n"), good)

        val files = report()
        assertEquals(listOf(1, 0), files.map { it.errors.size })
        assertEquals(File(good.toAbsolutePath().toString(), "java", models = 2), files.last())
        assertEquals(2, models.of(javaLoader).single().passThrough?.size)
    }

    @Test
    fun `file that cannot be read as models has an error`() {
        listOf(
            Triple(
                "language: java\npassThrough: [\n  - {function: \n", null,
                LoadProblem("Invalid YAML at line 3, column 3", listOf("expected the node content, but found '-'")),
            ),
            Triple(
                "language: java\npassThrough: a: b\n", null,
                LoadProblem("Invalid YAML at line 2, column 15", listOf("mapping values are not allowed here")),
            ),
            Triple(
                "language: java\n---\nlanguage: java\n", null,
                LoadProblem("Invalid YAML", listOf("Unexpected DocumentStart, expected StreamEnd")),
            ),
            Triple("", null, LoadProblem("The file is empty")),
            Triple("- language: java\n", null, LoadProblem("The file is not a map")),
            Triple("language: java\nlanguage: java\n", null, LoadProblem("Duplicate property `language` at line 2, column 1")),
            Triple("passThrough: []\n", null, LoadProblem("Missing the property `language`")),
            Triple("language: python\npassThrough: []\n", "python", LoadProblem("Unsupported language `python`, use java or go")),
        ).forEach { (text, language, problem) ->
            assertEquals(File(modelPath, language, models = 0).errors(problem), loadOne(text), text)
        }
    }

    @Test
    fun `java and go files without a valid passThrough have the same error`() {
        val cases = mapOf(
            "passThrough: 5\n" to
                LoadProblem("Invalid value of `passThrough` at line 2, column 14", listOf("Expected a list, but got a scalar value")),
            "source: []\n" to LoadProblem("Missing the property `passThrough`"),
            "sink: []\npassThrough: []\n" to LoadProblem("The property `passThrough` is empty at line 3, column 1"),
            "passThrough:\n" to LoadProblem("The property `passThrough` is empty at line 2, column 1"),
        )
        for (language in listOf("java", "go")) {
            val properties = (if (language == "java") javaLoader else goLoader).properties.sorted()
            val unknown = listOf("passthrough", "foo").associate { name ->
                "$name: 1\n" to LoadProblem("Unknown property `$name` at line 2, column 1", unknownName = UnknownName(name, properties))
            }
            (cases + unknown).forEach { (text, problem) ->
                assertEquals(
                    File(modelPath, language, models = 0).errors(problem),
                    loadOne("language: $language\n$text", setOf(language)),
                    "$language: $text",
                )
            }
        }
    }

    @Test
    fun `file whose only model is broken has the error of the model at its location, the same in java and go`() {
        fun model(function: String, rest: String) = "passThrough:\n- function: $function\n$rest"
        val sameInGo = mapOf(
            "  copy:\n  - from: foo\n    to: result\n" to LoadProblem("Invalid position `foo` at line 5, column 11"),
            "  copy:\n  - from: [arg(0), result]\n    to: result\n" to
                LoadProblem("Invalid access-path modifier `result` at line 5, column 11"),
            "  copy:\n  - from: {a: b}\n    to: result\n" to
                LoadProblem("Invalid value of `passThrough[0].copy[0].from` at line 5, column 11", listOf("expected a position or a list")),
            "  copy:\n  - from: arg(0)\n" to LoadProblem("Missing the property `to` in `passThrough[0].copy[0]` at line 5, column 5"),
            "  copy:\n  - to: result\n" to LoadProblem("Missing the property `from` in `passThrough[0].copy[0]` at line 5, column 5"),
            "  copy:\n  - 5\n" to
                LoadProblem("Invalid value of `passThrough[0].copy[0]` at line 5, column 5", listOf("Expected an object, but got a scalar value")),
            "  copy: 5\n" to
                LoadProblem("Invalid value of `passThrough[0].copy` at line 4, column 9", listOf("Expected a list, but got a scalar value")),
            "" to LoadProblem("Missing the property `copy` in `passThrough[0]` at line 3, column 3"),
        )
        val javaOnly = mapOf(
            "  copy:\n  - from: []\n    to: result\n" to LoadProblem("Invalid position `[]` at line 5, column 11"),
            "  cpy: []\n" to LoadProblem(
                "Unknown property `cpy` at line 4, column 3",
                unknownName = UnknownName(
                    "cpy",
                    listOf(
                        "bypassVerification", "condition", "copy", "function", "info", "overrides", "serializedId",
                        "signature", "taintCopyOnly",
                    ),
                ),
            ),
            "  signature: int\n  copy: []\n" to LoadProblem("Invalid signature `int` at line 4, column 14"),
            "  condition: false\n  copy: []\n" to
                LoadProblem("Invalid value of `passThrough[0].condition` at line 4, column 14", listOf("expected `true` or a map")),
            "  condition: {tainte: x, pos: arg(0)}\n  copy: []\n" to LoadProblem(
                "Unknown condition `tainte` at line 4, column 14",
                unknownName = UnknownName(
                    "tainte",
                    listOf(
                        "allOf", "annotatedWith", "anyOf", "constantEq", "constantGt", "constantLt", "constantMatches",
                        "isConstant", "isNull", "not", "tainted", "typeIs",
                    ),
                ),
            ),
            "  condition: {tainte: x, typ: y}\n  copy: []\n" to
                LoadProblem("Invalid value of `passThrough[0].condition` at line 4, column 14", listOf("expected one condition")),
        )

        (sameInGo + javaOnly).forEach { (rest, problem) ->
            assertEquals(listOf(problem), loadOne("language: java\n${model("com.foo.Wrapper#wrap", rest)}").errors, rest)
        }
        val goModel = mapOf(
            "  cpy: []\n" to
                LoadProblem("Unknown property `cpy` at line 4, column 3", unknownName = UnknownName("cpy", listOf("copy", "function", "taintCopyOnly"))),
        )
        (sameInGo + goModel).forEach { (rest, problem) ->
            assertEquals(listOf(problem), loadOne("language: go\n${model("{ package: p, name: n }", rest)}", setOf("go")).errors, rest)
        }
        assertEquals(
            loadOne("language: java\npassThrough:\n- 5\n- copy: []\n").errors.single(),
            loadOne("language: go\npassThrough:\n- 5\n- copy: []\n", languages = setOf("go")).errors.first(),
        )
    }

    @Test
    fun `go errors of dropped models name the property in its map`() {
        val file = loadOne(
            """
                language: go
                passThrough:
                - copy: [{ from: arg(0), to: result }]
                - function: { name: n }
                  copy: [{ from: arg(0), to: result }]
                - function: { package: p, name: n, receiver: true }
                  copy: [{ from: arg(0), to: result }]
                - function: { package: p, name: n }
                  copy: []
            """.trimIndent(),
            languages = setOf("go"),
        )

        assertEquals(
            File(modelPath, "go", models = 0).errors(
                LoadProblem("Missing the property `function` in `passThrough[0]` at line 3, column 3"),
                LoadProblem("Missing the property `package` in `passThrough[1].function` at line 4, column 13"),
                LoadProblem(
                    "Missing the property `type` in `passThrough[2].function` at line 6, column 13",
                    listOf("required with `receiver: true`"),
                ),
                LoadProblem("The property `passThrough[3].copy` is empty at line 9, column 3"),
            ),
            file,
        )
    }

    @Test
    fun `java file ignores the properties other than passThrough one by one`() {
        assertEquals(
            File(modelPath, "java", models = 2).warnings(
                LoadProblem("Ignored the property `source` at line 12, column 1"),
                LoadProblem("Ignored the property `sink` at line 13, column 1"),
            ),
            loadOne("$javaModels\nsource: []\nsink: []\n"),
        )
    }

    @Test
    fun `go file warns of each broken model and copy item in the words of its error and ignores the properties other than passThrough`() {
        val text = """
            language: go
            passThrough:
            - function: { package: p, type: T, name: n, receiver: true }
              copy:
              - { from: arg(0), to: result }
              - { from: arg(1) }
              - { from: {a: b}, to: result }
              - 5
            - 5
            - function: Decode
            - function: { package: p }
            - function: { package: p, name: n }
              copy: [{ from: arg(0) }]
            - function: { package: p, name: n, receiver: true }
              copy: [{ from: arg(0), to: result }]
            - function: { package: p, name: n }
              copy: []
            - function: { name: Decode }
              copy: [{ from: arg(0), to: result }]
            - function: { package: p, name: Split }
            - function: { package: p, name: Kept }
              copy: [{ from: foo, to: result }, { from: arg(0), to: result }]
            - function: { package: p, name: n, receiver: yes }
              copy: [{ from: arg(0), to: result }]
            - function: { package: p, name: n, typ: T }
              copy: [{ from: arg(0), to: result }]
            - function: { package: p, name: Marked }
              taintCopyOnly: true
              copy: [{ from: arg(0), to: result, taintKind: k }, { from: arg(0), to: result, kind: k }]
            source: []
            sinks: []
        """.trimIndent()
        val models = load(file("model.yaml", text), languages = setOf("go"))

        val objectExpected = listOf("Expected an object, but got a scalar value")
        assertEquals(
            File(modelPath, "go", models = 3).warnings(
                LoadProblem("Ignored the property `source` at line 30, column 1"),
                LoadProblem(
                    "Ignored the unknown property `sinks` at line 31, column 1",
                    unknownName = UnknownName("sinks", goLoader.properties.sorted()),
                ),
                LoadProblem("Missing the property `to` in `passThrough[0].copy[1]` at line 6, column 5"),
                LoadProblem("Invalid value of `passThrough[0].copy[2].from` at line 7, column 13", listOf("expected a position or a list")),
                LoadProblem("Invalid value of `passThrough[0].copy[3]` at line 8, column 5", objectExpected),
                LoadProblem("Invalid value of `passThrough[1]` at line 9, column 3", objectExpected),
                LoadProblem("Invalid value of `passThrough[2].function` at line 10, column 13", objectExpected),
                LoadProblem("Missing the property `name` in `passThrough[3].function` at line 11, column 13"),
                LoadProblem("Missing the property `to` in `passThrough[4].copy[0]` at line 13, column 10"),
                LoadProblem(
                    "Missing the property `type` in `passThrough[5].function` at line 14, column 13",
                    listOf("required with `receiver: true`"),
                ),
                LoadProblem("The property `passThrough[6].copy` is empty at line 17, column 3"),
                LoadProblem("Missing the property `package` in `passThrough[7].function` at line 18, column 13"),
                LoadProblem("Missing the property `copy` in `passThrough[8]` at line 20, column 3"),
                LoadProblem("Invalid position `foo` at line 22, column 18"),
                LoadProblem(
                    "Invalid value of `passThrough[10].function.receiver` at line 23, column 46",
                    listOf("expected `true` or `false`"),
                ),
                LoadProblem(
                    "Unknown property `typ` at line 25, column 36",
                    unknownName = UnknownName("typ", listOf("name", "package", "receiver", "type")),
                ),
                LoadProblem(
                    "Unknown property `kind` at line 29, column 82",
                    unknownName = UnknownName("kind", listOf("from", "taintKind", "to")),
                ),
            ),
            report().single(),
        )
        val rules = models.of(goLoader).single().passThrough
        assertEquals(4, rules.size)
        assertEquals("k", rules.last().copy.single().taintKind)
    }

    @Test
    fun `file of a language without a project is not loaded`() {
        val path = file("go.yaml", goModels)
        val models = load(path, languages = setOf("java"))

        assertEquals(File(path.toAbsolutePath().toString(), "go", models = 0), report().single())
        assertEquals(emptyList(), models.of(goLoader))
    }

    @Test
    fun `missing path and file of another type are errors`() {
        val missing = tmp.resolve("missing.yaml")
        val json = file("models.json", javaModels)
        load(missing, json)

        assertEquals(
            listOf(
                File(missing.toAbsolutePath().toString(), models = 0).errors(LoadProblem("The path does not exist")),
                File(json.toAbsolutePath().toString(), models = 0)
                    .errors(LoadProblem("Unsupported file extension `.json`, use .yaml or .yml")),
            ),
            report(),
        )
    }

    @Test
    fun `report has problem lists and writes causes and the unknown name only when there are some`() {
        load(
            tmp.resolve("missing.yaml"),
            file("python.yaml", "language: python\n"),
            file("schema.yaml", "language: java\npassThrough: 5\n"),
            file("unknown.yaml", "language: java\nfoo: 1\n"),
            file("good.yaml", javaModels),
        )

        val files = Json.parseToJsonElement(reportFile.readText()).jsonObject.getValue("files").jsonArray
            .map { it.jsonObject }
        assertEquals(
            listOf(
                setOf("path", "models", "errors"),
                setOf("path", "language", "models", "errors"),
                setOf("path", "language", "models", "errors"),
                setOf("path", "language", "models", "errors"),
                setOf("path", "language", "models"),
            ),
            files.map { it.keys },
        )
        assertEquals(
            listOf(setOf("message"), setOf("message"), setOf("message", "causes"), setOf("message", "unknownName")),
            files.take(4).map { it.getValue("errors").jsonArray.single().jsonObject.keys },
        )
    }

    @Test
    fun `mixed run with a broken file writes one report with the models of every language`() {
        val options = object : CommonProjectAnalyzer.OptionProvider {
            override fun commonOptions() = CommonAnalysisOptions(
                customApproximationConfig = listOf(
                    file("broken.yaml", "language: java\npassThrough: 5\n"),
                    file("java.yaml", javaModels),
                    file("go.yaml", goModels),
                ),
                passthroughApproximationLoadReport = reportFile,
            )
            override fun javaOptions() = ProjectAnalysisOptions(common = commonOptions())
            override fun goOptions() = GoProjectAnalysisOptions(common = commonOptions())
        }
        val project = Project(
            javaProjects = listOf(JavaProject()),
            goProjects = listOf(GoProject(tmp.resolve("missing"))),
        )

        val status = CommonProjectAnalyzer(project, tmp.resolve("out"), runInTestMode = false, options).run()

        assertEquals(ProjectAnalysisStatus.OK, status)
        val files = report()
        assertEquals(listOf("java", "java", "go"), files.map { it.language })
        assertEquals(listOf(0, 2, 1), files.map { it.models })
        assertEquals(1, files.first().errors.size)
    }
}
