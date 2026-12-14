package org.opentaint.common.sast.sarif

import com.github.ajalt.clikt.testing.test
import org.junit.jupiter.api.io.TempDir
import org.opentaint.jvm.sast.runner.ProjectAnalyzerRunner
import org.opentaint.project.GoProject
import org.opentaint.project.JavaProject
import java.io.File
import java.nio.file.Path
import kotlin.io.path.Path
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class SarifPathsTest {
    private val model = Path("model").toAbsolutePath()
    private val scanModel = SarifGenerationOptions(modelRoot = model)
    private val scan = scanModel.copy(uriBase = "/shop/", useOriginalPaths = true)

    @Test
    fun `original paths require a base URI`(@TempDir dir: Path) {
        val project = dir.resolve("project.yaml")
        project.writeText("{}")
        val result = ProjectAnalyzerRunner().test(listOf(
            "--project", project.toString(), "--output-dir", dir.toString(), "--sarif-use-original-paths"
        ))
        assertNotEquals(0, result.statusCode)
        assertContains(result.output, "--sarif-use-original-paths requires --sarif-uri-base")
    }

    @Test
    fun `overriding the base alone keeps paths relative to the model`() {
        val project = GoProject(model.resolve("go_0"), relativePath = "services/api")
        val file = project.projectDir.resolve("main.go")
        val default = SarifPaths(project, scanModel)
        val custom = SarifPaths(project, scanModel.copy(uriBase = "/custom/"))
        assertEquals(model.toString() + File.separator, default.originalUriBaseIds?.get("%SRCROOT%")?.uri)
        assertEquals("/custom/", custom.originalUriBaseIds?.get("%SRCROOT%")?.uri)
        assertEquals("go_0/main.go", default.uri(file))
        assertEquals("go_0/main.go", custom.uri(file))
    }

    @Test
    fun `a cached model can report either the original files or their copies`() {
        val api = GoProject(model.resolve("go_0"), relativePath = "services/api")
        val gen = GoProject(model.resolve("go_1"), relativePath = "tools/gen")
        val backend = JavaProject(model.resolve("java_0/sources"), relativePath = "backend")

        assertEquals("services/api/main.go", SarifPaths(api, scan).uri(api.projectDir.resolve("main.go")))
        assertEquals("tools/gen/main.go", SarifPaths(gen, scan).uri(gen.projectDir.resolve("main.go")))
        assertEquals("go_1/main.go", SarifPaths(gen, scanModel).uri(gen.projectDir.resolve("main.go")))

        val app = model.resolve("java_0/sources/app/src/App.kt")
        assertEquals("backend/app/src/App.kt", SarifPaths(backend, scan).uri(app))
        assertEquals("java_0/sources/app/src/App.kt", SarifPaths(backend, scanModel).uri(app))
    }

    @Test
    fun `legacy and root projects have no extra source path component`() {
        val sources = model.resolve("sources")
        val file = sources.resolve("src/App.java")
        val legacy = JavaProject(sources)
        assertEquals("src/App.java", SarifPaths(legacy, scan).uri(file))
        assertEquals("src/App.java", SarifPaths(legacy.copy(relativePath = "."), scan).uri(file))
        assertEquals("sources/src/App.java", SarifPaths(legacy, scanModel).uri(file))
    }

    @Test
    fun `external sources keep the actual source root`() {
        val sources = model.resolveSibling("external")
        val project = JavaProject(sources, relativePath = "backend")
        for (options in listOf(scanModel, scanModel.copy(uriBase = "/custom/"))) {
            val paths = SarifPaths(project, options)
            assertEquals(sources.toString(), paths.originalUriBaseIds?.get("%SRCROOT%")?.uri)
            assertEquals("App.java", paths.uri(sources.resolve("App.java")))
        }
    }
}
