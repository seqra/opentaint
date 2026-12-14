package org.opentaint.common.sast.sarif

import java.nio.file.Path

data class SarifGenerationOptions(
    val sarifFileName: String = DEFAULT_FILE_NAME,
    val sarifCodeFlowLimit: Int? = null,
    val useSemgrepStyleId: Boolean = false,
    val toolVersion: String = DEFAULT_VERSION,
    val toolSemanticVersion: String = DEFAULT_SEMANTIC_VERSION,
    val uriBase: String? = null,
    val modelRoot: Path? = null,
    val useOriginalPaths: Boolean = false,
    val generateFingerprint: Boolean = false,
) {
    companion object {
        const val DEFAULT_FILE_NAME = "report-ifds.sarif"
        const val LOCATION_URI = "%SRCROOT%"
        const val DEFAULT_VERSION = "latest"
        const val DEFAULT_SEMANTIC_VERSION = "latest"
    }
}