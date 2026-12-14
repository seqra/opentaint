package org.opentaint.common.sast.sarif

import org.opentaint.project.GoProject
import org.opentaint.project.JavaProject
import kotlin.io.path.Path
import kotlin.test.Test
import kotlin.test.assertEquals

class SarifPathsTest {
    private val model = Path("model").toAbsolutePath()
    private val scan = SarifGenerationOptions(uriBase = "/shop/")
    private val scanModel = SarifGenerationOptions(uriBase = "/model/", modelRoot = model)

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
    fun `external sources and standalone runs keep the actual source root`() {
        val sources = model.resolveSibling("external")
        val project = JavaProject(sources, relativePath = "backend")
        for (options in listOf(scanModel, SarifGenerationOptions())) {
            val paths = SarifPaths(project, options)
            assertEquals(sources.toString(), paths.originalUriBaseIds?.get("%SRCROOT%")?.uri)
            assertEquals("App.java", paths.uri(sources.resolve("App.java")))
        }
    }
}
