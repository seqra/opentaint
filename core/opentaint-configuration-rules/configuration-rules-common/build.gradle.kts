import OpentaintIrDependency.opentaint_ir_api_common
import org.opentaint.common.KotlinDependency

plugins {
    id("kotlin-conventions")
    kotlinSerialization()
}

dependencies {
    implementation(KotlinDependency.Libs.kotlinx_serialization_core)
    implementation(KotlinDependency.Libs.kaml)
    implementation(KotlinDependency.Libs.snakeyaml_engine_kmp)
    implementation(opentaint_ir_api_common)
}
