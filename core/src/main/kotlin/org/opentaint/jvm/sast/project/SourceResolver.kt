package org.opentaint.jvm.sast.project

import org.opentaint.ir.api.jvm.RegisteredLocation
import org.opentaint.jvm.sast.JIRSourceFileResolver
import java.nio.file.Path

fun ProjectClasses.sourceResolver(): JIRSourceFileResolver {
    val locationSourceRoots = hashMapOf<RegisteredLocation, Path>()
    for ((loc, module) in locationProjectModules) {
        locationSourceRoots[loc] = module.moduleSourceRoot ?: continue
    }

    return JIRSourceFileResolver(locationSourceRoots)
}
