package org.opentaint.common.sast.sarif

import io.github.detekt.sarif4k.ArtifactLocation
import org.opentaint.project.CommonProject
import java.io.File
import java.nio.file.Path
import kotlin.io.path.absolutePathString
import kotlin.io.path.invariantSeparatorsPathString
import kotlin.io.path.relativeTo
import kotlin.io.path.relativeToOrNull

/** Reports files from one project relative to the scan root or the model directory. */
class SarifPaths(project: CommonProject, options: SarifGenerationOptions) {
    private val sourceRoot = project.sourceRoot()?.normalize()
    private val prefix: String?
    val originalUriBaseIds: Map<String, ArtifactLocation>?

    init {
        val modelRoot = options.modelRoot
        val base: String?
        when {
            modelRoot != null && sourceRoot != null && sourceRoot.startsWith(modelRoot) -> {
                base = options.uriBase ?: modelRoot.absolutePathString() + File.separator
                prefix = sourceRoot.relativeTo(modelRoot).invariantSeparatorsPathString
            }
            modelRoot == null && options.uriBase != null -> {
                base = options.uriBase
                prefix = project.relativePath
            }
            else -> {
                // A standalone analyzer or a model referencing external sources uses the actual source root.
                base = sourceRoot?.absolutePathString()
                prefix = null
            }
        }
        originalUriBaseIds = base?.let { mapOf(SarifGenerationOptions.LOCATION_URI to ArtifactLocation(uri = it)) }
    }

    fun uri(path: Path): String {
        val local = sourceRoot?.let { path.relativeToOrNull(it) } ?: path
        val name = local.invariantSeparatorsPathString
        if (prefix.isNullOrEmpty() || prefix == "." || local.isAbsolute || local.startsWith("..")) return name
        return "$prefix/$name"
    }
}
