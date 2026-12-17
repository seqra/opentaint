package org.opentaint.project

import com.github.ajalt.clikt.core.main
import java.nio.file.Files
import kotlin.io.path.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals

class PortableProjectTest {
    private val dir = Files.createTempDirectory("portable-project")
    private val sources = dir.resolve("shop").createDirectories()
    private val model = dir.resolve("model")

    private fun build(vararg args: String): Project {
        ProjectAutoBuilder().main(listOf(
            "--project-root-dir", sources.toString(),
            "--build", "portable", "--result-dir", model.toString(),
            "--logs-file", dir.resolve("build.log").toString(),
            *args,
        ))
        return Project.load(model.resolve("project.yaml"))
    }

    @Test
    fun `Java alone uses the same layout as a mixed project`() {
        val classes = dir.resolve("classes").createDirectories()
        val project = build("--build-type", "cp", "--cp", classes.toString(), "--pkg", "demo")
        val java = project.javaProjects.single()
        assertEquals(".", java.relativePath)
        assertEquals(Path("java_0/sources"), java.sourceRoot)
        assertEquals(java.sourceRoot, java.modules.single().moduleSourceRoot)
    }

    @Test
    fun `Go module locations survive packing and moving the model`() {
        val modules = setOf("services/api", "tools/gen")
        for (module in modules) {
            sources.resolve(module).createDirectories().resolve("go.mod").writeText("module example.com/$module")
        }
        val project = build().resolve(dir.resolve("moved"))
        assertEquals(modules, project.goProjects.map { it.relativePath }.toSet())
    }
}
