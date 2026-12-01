package org.opentaint.semgrep.pattern.conversion

import org.opentaint.semgrep.pattern.AddExpr
import org.opentaint.semgrep.pattern.Annotation
import org.opentaint.semgrep.pattern.AnonymousMetavar
import org.opentaint.semgrep.pattern.AnonymousName
import org.opentaint.semgrep.pattern.ArrayAccess
import org.opentaint.semgrep.pattern.BoolConstant
import org.opentaint.semgrep.pattern.CatchStatement
import org.opentaint.semgrep.pattern.ClassDeclaration
import org.opentaint.semgrep.pattern.ConcreteName
import org.opentaint.semgrep.pattern.DeepExpr
import org.opentaint.semgrep.pattern.Ellipsis
import org.opentaint.semgrep.pattern.EllipsisArgumentPrefix
import org.opentaint.semgrep.pattern.EllipsisMetavar
import org.opentaint.semgrep.pattern.EllipsisMethodInvocations
import org.opentaint.semgrep.pattern.EmptyPatternSequence
import org.opentaint.semgrep.pattern.FieldAccess
import org.opentaint.semgrep.pattern.FormalArgument
import org.opentaint.semgrep.pattern.Identifier
import org.opentaint.semgrep.pattern.ImportStatement
import org.opentaint.semgrep.pattern.IntLiteral
import org.opentaint.semgrep.pattern.Metavar
import org.opentaint.semgrep.pattern.MetavarName
import org.opentaint.semgrep.pattern.MethodArguments
import org.opentaint.semgrep.pattern.MethodDeclaration
import org.opentaint.semgrep.pattern.MethodInvocation
import org.opentaint.semgrep.pattern.Modifier
import org.opentaint.semgrep.pattern.NamedValue
import org.opentaint.semgrep.pattern.NullLiteral
import org.opentaint.semgrep.pattern.ObjectCreation
import org.opentaint.semgrep.pattern.PatternSequence
import org.opentaint.semgrep.pattern.ReturnStmt
import org.opentaint.semgrep.pattern.SemgrepJavaPattern
import org.opentaint.semgrep.pattern.StarMetavarName
import org.opentaint.semgrep.pattern.StaticFieldAccess
import org.opentaint.semgrep.pattern.StringEllipsis
import org.opentaint.semgrep.pattern.StringLiteral
import org.opentaint.semgrep.pattern.ThisExpr
import org.opentaint.semgrep.pattern.TypeName
import org.opentaint.semgrep.pattern.TypedMetavar
import org.opentaint.semgrep.pattern.VariableAssignment
import org.opentaint.semgrep.pattern.conversion.ParamCondition.StringValueMetaVar
import org.opentaint.semgrep.pattern.conversion.SemgrepPatternAction.ClassConstraint
import org.opentaint.semgrep.pattern.conversion.SemgrepPatternAction.SignatureModifier
import org.opentaint.semgrep.pattern.conversion.SemgrepPatternAction.SignatureModifierValue
import org.opentaint.semgrep.pattern.conversion.SemgrepPatternAction.SignatureName

class PatternToActionListConverter: ActionListBuilder<SemgrepJavaPattern> {
    private var nextArtificialMetavarId = 0

    private fun provideArtificialMetavar(): MetavarAtom {
        return MetavarAtom.createArtificial("${nextArtificialMetavarId++}")
    }

    val failedTransformations = mutableMapOf<String, Int>()

    private fun transformationFailed(reason: String): Nothing {
        throw TransformationFailed(reason)
    }

    override fun createActionList(pattern: SemgrepJavaPattern): PatternResult<SemgrepPatternActionList> = try {
        PatternResult.Ok(transformPatternToActionList(pattern, isRootPattern = true))
    } catch (ex: TransformationFailed) {
        val reason = ex.message
        val oldValue = failedTransformations.getOrDefault(reason, 0)
        failedTransformations[reason] = oldValue + 1

        PatternResult.Failure(isSyntaxError = false, listOf(reason))
    }

    private fun transformPatternToActionList(
        pattern: SemgrepJavaPattern,
        isRootPattern: Boolean = false
    ): SemgrepPatternActionList = when (pattern) {
            is Ellipsis -> SemgrepPatternActionList(emptyList(), hasEllipsisInTheEnd = true, hasEllipsisInTheBeginning = true)
            is EmptyPatternSequence -> SemgrepPatternActionList(emptyList(), hasEllipsisInTheEnd = false , hasEllipsisInTheBeginning = false)
            is PatternSequence -> transformPatternSequence(pattern)
            is MethodInvocation -> transformMethodInvocation(pattern)
            is ObjectCreation -> transformObjectCreation(pattern)
            is VariableAssignment -> transformVariableAssignment(pattern)
            is MethodDeclaration -> transformMethodDeclaration(pattern)
            is ClassDeclaration -> transformClassDeclaration(pattern)
            is EllipsisMethodInvocations -> transformEllipsisMethodInvocations(pattern)
            is ReturnStmt -> transformReturnStmt(pattern)
            is AddExpr,
            is BoolConstant,
            is FieldAccess,
            is ArrayAccess,
            is StaticFieldAccess,
            is FormalArgument,
            is Identifier,
            is Metavar,
            is MethodArguments,
            is StringEllipsis,
            is StringLiteral,
            is ThisExpr,
            is TypedMetavar,
            is Annotation,
            is NamedValue,
            is NullLiteral,
            is ImportStatement,
            is CatchStatement,
            is DeepExpr,
            is EllipsisMetavar,
            is AnonymousMetavar,
            is IntLiteral -> {
                val element = if (isRootPattern) "a pattern" else "a statement"
                transformationFailed("$element must be a call, an object creation, an assignment, a return, or a declaration")
            }
        }

    private fun transformPatternIntoParamCondition(pattern: SemgrepJavaPattern): ParamCondition? {
        return when (pattern) {
            is BoolConstant -> SpecificBoolValue(pattern.value)
            is IntLiteral -> SpecificIntValue(pattern.value)
            is NullLiteral -> SpecificNullValue

            is StringLiteral -> when (val value = pattern.content) {
                is ConcreteName -> SpecificStringValue(value.name)
                is MetavarName -> StringValueMetaVar(MetavarAtom.create(value.metavarName))
                is StarMetavarName -> transformationFailed("a string literal cannot be a starred metavariable")
                is AnonymousName -> ParamCondition.AnyStringLiteral
            }

            is StringEllipsis -> {
                ParamCondition.AnyStringLiteral
            }

            is Metavar -> {
                IsMetavar(MetavarAtom.create(pattern.name), star = pattern.star)
            }

            is AnonymousMetavar -> {
                ParamCondition.True
            }

            is TypedMetavar -> {
                if (isGeneratedMethodInvocationObjMetaVar(pattern.name)) {
                    return ParamCondition.True
                }

                val typeName = transformTypeName(pattern.type)
                ParamCondition.And(
                    listOf(
                        IsMetavar(MetavarAtom.create(pattern.name), star = pattern.star),
                        ParamCondition.TypeIs(typeName)
                    )
                )
            }

            is StaticFieldAccess -> {
                val type = transformTypeName(pattern.classTypeName)

                when (val fn = pattern.fieldName) {
                    is ConcreteName -> {
                        ParamCondition.SpecificStaticFieldValue(fn.name, type)
                    }

                    is MetavarName, is StarMetavarName, is AnonymousName -> {
                        transformationFailed("the name of a static field cannot be a metavariable")
                    }
                }
            }

            is ArrayAccess -> {
                if (pattern.arrayIndex !is Ellipsis) {
                    transformationFailed("an array index other than `...` is not supported")
                }

                when (val obj = pattern.obj) {
                    // `$X[...]` array-element access: we don't model the concrete index. Force the
                    // metavar starred so it compiles to whole-object / any-field taint, which
                    // subsumes array-element (`[*]`) taint via the any-accessor machinery — the same
                    // mechanism that now backs array/vararg sinks in the taint config (the old
                    // runtime array-element condition reader has been replaced by an any-field check).
                    is Metavar -> return transformPatternIntoParamCondition(obj.copy(star = true))
                    is TypedMetavar -> return transformPatternIntoParamCondition(obj.copy(star = true))
                    else -> transformationFailed("an array other than a metavariable is not supported")
                }
            }

            is Ellipsis,
            is AddExpr,
            is EllipsisMethodInvocations,
            is EmptyPatternSequence,
            is FieldAccess,
            is FormalArgument,
            is Identifier,
            is MethodArguments,
            is MethodDeclaration,
            is MethodInvocation,
            is ObjectCreation,
            is PatternSequence,
            is ReturnStmt,
            is ThisExpr,
            is VariableAssignment,
            is Annotation,
            is ClassDeclaration,
            is NamedValue,
            is ImportStatement,
            is CatchStatement,
            is DeepExpr,
            is EllipsisMetavar -> null
        }
    }

    private val primitiveTypeNames by lazy {
        hashSetOf("byte", "short", "char", "int", "long", "float", "double", "boolean")
    }

    private fun transformTypeName(typeName: TypeName): TypeConstraint = when (typeName) {
        is TypeName.SimpleTypeName -> transformSimpleTypeName(typeName)
        is TypeName.ArrayTypeName -> {
            val elementTypePattern = transformTypeName(typeName.elementType)
            javaArray(elementTypePattern)
        }
        is TypeName.WildcardTypeName -> TypeConstraint.Any
    }

    private fun transformSimpleTypeName(typeName: TypeName.SimpleTypeName): TypeConstraint {
        val typeArgs = typeName.typeArgs.map { transformTypeName(it) }

        if (typeName.dotSeparatedParts.size == 1) {
            val name = typeName.dotSeparatedParts.single()
            if (name is MetavarName) return TypeConstraint.MetaVar(name.metavarName)
        }

        val concreteNames = typeName.dotSeparatedParts.filterIsInstance<ConcreteName>()
        if (concreteNames.size == typeName.dotSeparatedParts.size) {
            if (concreteNames.size == 1) {
                val className = concreteNames.single().name
                if (className.first().isUpperCase()) {
                    return javaClass(className, typeArgs)
                }

                if (className in primitiveTypeNames) {
                    return javaPrimitive(className)
                }

                transformationFailed("the type `$className` is not supported")
            }

            val fqn = concreteNames.joinToString(".") { it.name }
            return javaFq(fqn, typeArgs)
        }

        transformationFailed("a qualified type name with a metavariable is not supported")
    }

    private fun transformPatternSequence(pattern: PatternSequence): SemgrepPatternActionList {
        val first = transformPatternToActionList(pattern.first)
        val second = transformPatternToActionList(pattern.second)

        var endEllipsis = second.hasEllipsisInTheEnd
        if (endEllipsis) {
            if (second.actions.isEmpty() && first.actions.lastOrNull() is SemgrepPatternAction.MethodExit) {
                endEllipsis = false
            }
        }

        return SemgrepPatternActionList(
            first.actions + second.actions,
            hasEllipsisInTheEnd = endEllipsis,
            hasEllipsisInTheBeginning = first.hasEllipsisInTheBeginning,
        )
    }

    private fun transformPatternIntoParamConditionWithActions(
        pattern: SemgrepJavaPattern
    ): Pair<List<SemgrepPatternAction>, ParamCondition?>? {
        if (pattern is EllipsisArgumentPrefix) {
            return null
        }

        val objCondition = transformPatternIntoParamCondition(pattern)
        if (objCondition != null) {
            return emptyList<SemgrepPatternAction>() to objCondition
        }
        val objActionList = transformPatternToActionList(pattern)
        if (objActionList.actions.isEmpty()) {
            return emptyList<SemgrepPatternAction>() to null
        }

        val (result, metavar) = objActionList.actions.ensureLastActionMetaVar()
        return result to IsMetavar(metavar)
    }

    private fun List<SemgrepPatternAction>.ensureLastActionMetaVar(): Pair<List<SemgrepPatternAction>, MetavarAtom> {
        val lastAction = last()
        val lastResult = lastAction.result
        if (lastResult != null) {
            if (lastResult is IsMetavar) return this to lastResult.metavar
            error("Last action result is complex")
        }

        val result = toMutableList()
        val metavar = provideArtificialMetavar()
        val newLastAction = lastAction.setResultCondition(IsMetavar(metavar))
        result[result.lastIndex] = newLastAction
        return result to metavar
    }

    private fun methodArgumentsToPatternList(pattern: MethodArguments): List<SemgrepJavaPattern> =
        parseMethodArgs(pattern)

    private fun tryConvertPatternIntoTypeName(pattern: SemgrepJavaPattern): TypeConstraint? {
        if (pattern !is TypedMetavar) return null
        return transformTypeName(pattern.type)
    }

    private fun transformMethodInvocation(pattern: MethodInvocation): SemgrepPatternActionList {
        val methodName = when (val name = pattern.methodName) {
            is ConcreteName -> SignatureName.Concrete(name.name)
            is MetavarName -> SignatureName.MetaVar(name.metavarName)
            is StarMetavarName -> transformationFailed("a method name cannot be a starred metavariable")
            is AnonymousName -> transformationFailed("a method name cannot be `\$_`")
        }

        val actionList = mutableListOf<SemgrepPatternAction>()

        val className = pattern.obj?.let { tryConvertPatternIntoTypeName(it) }

        val objCondition = pattern.obj?.let { objPattern ->
            val (actions, cond) = transformPatternIntoParamConditionWithActions(objPattern)
                ?: transformationFailed("the object of a call is not supported")

            actionList += actions
            cond
        }

        val (argActions, argsConditions) = generateParamConditions(pattern.args)

        actionList += argActions

        val methodInvocationAction = SemgrepPatternAction.MethodCall(
            methodName = methodName,
            result = null,
            params = argsConditions,
            obj = objCondition,
            enclosingClassName = className,
        )
        actionList += methodInvocationAction
        return SemgrepPatternActionList(actionList, hasEllipsisInTheEnd = false, hasEllipsisInTheBeginning = false)
    }

    private fun transformEllipsisMethodInvocations(pattern: EllipsisMethodInvocations): SemgrepPatternActionList {
        val actionList = mutableListOf<SemgrepPatternAction>()

        val className = tryConvertPatternIntoTypeName(pattern.obj)

        val (actions, objCondition) = transformPatternIntoParamConditionWithActions(pattern.obj)
                ?: transformationFailed("the object of a call is not supported")
        actionList += actions

        val methodInvocationAction = SemgrepPatternAction.MethodCall(
            methodName = SignatureName.AnyName,
            result = null,
            params = ParamConstraint.Partial(emptyList()),
            obj = objCondition,
            enclosingClassName = className ?: TypeConstraint.Any,
        )
        actionList += methodInvocationAction
        return SemgrepPatternActionList(actionList, hasEllipsisInTheEnd = false, hasEllipsisInTheBeginning = false)
    }

    private fun generateParamConditions(
        args: MethodArguments
    ): Pair<List<SemgrepPatternAction>, ParamConstraint> {
        val parsedArgs = methodArgumentsToPatternList(args)

        val allActions = mutableListOf<SemgrepPatternAction>()
        val patterns = mutableListOf<ParamPattern>()
        var paramIdxConcrete = true
        for ((i, arg) in parsedArgs.withIndex()) {
            if (arg is EllipsisArgumentPrefix) {
                paramIdxConcrete = false
                continue
            }

            val (actions, cond) = transformPatternIntoParamConditionWithActions(arg)
                ?: transformationFailed("an argument of a call is not supported")

            allActions += actions

            val position = if (paramIdxConcrete) {
                ParamPosition.Concrete(i)
            } else {
                val classifier = when (arg) {
                    is Metavar -> arg.name
                    is TypedMetavar -> arg.name
                    else -> "*->$i"
                }

                ParamPosition.Any(paramClassifier = classifier)
            }

            val condition = cond ?: ParamCondition.True

            if (condition is ParamCondition.True && position is ParamPosition.Any) {
                continue
            }

            patterns += ParamPattern(position, condition)
        }

        if (paramIdxConcrete) {
            val concreteConditions = patterns.map { it.condition }
            return allActions to ParamConstraint.Concrete(concreteConditions)
        }

        val anyPatterns = patterns.count { it.position is ParamPosition.Any }
        if (anyPatterns > 1) {
            transformationFailed("only one argument after `...` can have a condition")
        }

        return allActions to ParamConstraint.Partial(patterns)
    }

    private fun transformVariableAssignment(pattern: VariableAssignment): SemgrepPatternActionList {
        if (pattern.variable is Ellipsis) {
            transformationFailed("an assignment to `...` is not supported")
        }

        val conditions = mutableListOf<ParamCondition.Atom>()
        if (pattern.type != null) {
            val typeName = transformTypeName(pattern.type)
            conditions += ParamCondition.TypeIs(typeName)
        }

        when (val v = pattern.variable) {
            is Metavar -> {
                conditions += IsMetavar(MetavarAtom.create(v.name), star = v.star)
            }

            is TypedMetavar -> {
                conditions += IsMetavar(MetavarAtom.create(v.name), star = v.star)

                val typeName = transformTypeName(v.type)
                conditions += ParamCondition.TypeIs(typeName)
            }

            else -> {
                transformationFailed("an assignment to a variable other than a metavariable is not supported")
            }
        }

        val actions = pattern.value?.let { transformPatternToActionList(it) }?.actions.orEmpty()
        if (actions.isEmpty()) {
            transformationFailed("an assignment of a value other than a call or an object creation is not supported")
        }

        val lastAction = actions.last()
        val newLastAction = lastAction.setResultCondition(ParamCondition.And(conditions))

        return SemgrepPatternActionList(
            actions.dropLast(1) + newLastAction,
            hasEllipsisInTheEnd = false,
            hasEllipsisInTheBeginning = false,
        )
    }

    private fun transformObjectCreation(pattern: ObjectCreation): SemgrepPatternActionList {
        val className = transformTypeName(pattern.type)

        val (argActions, argConditions) = generateParamConditions(pattern.args)

        val objectCreationAction = SemgrepPatternAction.ConstructorCall(
            className,
            result = null,
            argConditions,
        )

        return SemgrepPatternActionList(
            argActions + objectCreationAction,
            hasEllipsisInTheEnd = false,
            hasEllipsisInTheBeginning = false,
        )
    }

    private fun transformClassDeclaration(pattern: ClassDeclaration): SemgrepPatternActionList {
        val nameMetavar = (pattern.name as? MetavarName)?.metavarName
            ?: transformationFailed("a class name must be a metavariable")

        val classConstraints = mutableListOf<ClassConstraint>()

        if (pattern.extends != null) {
            classConstraints += ClassConstraint.SuperType(transformTypeName(pattern.extends))
        }

        if (pattern.implements.isNotEmpty()) {
            pattern.implements.mapTo(classConstraints) {
                ClassConstraint.SuperType(transformTypeName(it))
            }
        }

        pattern.modifiers.map { transformModifier(it) }
            .mapTo(classConstraints) { ClassConstraint.Signature(it) }

        val bodyActionList = transformPatternToActionList(pattern.body)
        if (bodyActionList.actions.isEmpty()) {
            val methodSignature = SemgrepPatternAction.MethodSignature(
                methodName = SignatureName.AnyName,
                ParamConstraint.Partial(emptyList()),
                modifiers = emptyList(),
                enclosingClassMetavar = nameMetavar,
                enclosingClassConstraints = classConstraints,
            )

            return SemgrepPatternActionList(
                listOf(methodSignature),
                hasEllipsisInTheEnd = true,
                hasEllipsisInTheBeginning = false
            )
        }

        val firstAction = bodyActionList.actions.first()
        if (firstAction !is SemgrepPatternAction.MethodSignature) {
            transformationFailed("a class body must start with a method declaration")
        }

        val signatureWithClass = firstAction.copy(
            enclosingClassMetavar = nameMetavar,
            enclosingClassConstraints = classConstraints,
        )

        return bodyActionList.copy(
            actions = listOf(signatureWithClass) + bodyActionList.actions.drop(1),
            hasEllipsisInTheBeginning = false
        )
    }

    private fun transformReturnStmt(pattern: ReturnStmt): SemgrepPatternActionList {
        val retValue = pattern.value
        val (actions, cond) = if (retValue == null) {
            emptyList<SemgrepPatternAction>() to null
        } else {
            transformPatternIntoParamConditionWithActions(retValue)
                ?: transformationFailed("the returned value is not supported")
        }

        val methodExit = SemgrepPatternAction.MethodExit(listOf(cond ?: ParamCondition.True))

        return SemgrepPatternActionList(
            actions + listOf(methodExit),
            hasEllipsisInTheBeginning = false,
            hasEllipsisInTheEnd = false
        )
    }

    private fun transformMethodDeclaration(pattern: MethodDeclaration): SemgrepPatternActionList {
        val bodyPattern = transformPatternToActionList(pattern.body)
        val params = methodArgumentsToPatternList(pattern.args)

        val methodName = when (val name = pattern.name) {
            is ConcreteName -> SignatureName.Concrete(name.name)
            is MetavarName -> SignatureName.MetaVar(name.metavarName)
            is StarMetavarName -> transformationFailed("a method name cannot be a starred metavariable")
            is AnonymousName -> transformationFailed("a method name cannot be `\$_`")
        }

        val returnTypePattern: TypeConstraint? = pattern.returnType?.let { transformTypeName(it) }

        val paramConditions = mutableListOf<ParamPattern>()

        var idxIsConcrete = true
        for ((i, param) in params.withIndex()) {
            when (param) {
                is FormalArgument -> {
                    val position = if (idxIsConcrete) {
                        ParamPosition.Concrete(i)
                    } else {
                        val positionName = when (val name = param.name) {
                            is ConcreteName -> name.name
                            is MetavarName -> name.metavarName
                            is StarMetavarName -> name.metavarName
                            is AnonymousName -> "*"
                        }
                        ParamPosition.Any(paramClassifier = positionName)
                    }

                    val paramModifiers = param.modifiers.map { transformModifier(it) }
                    paramModifiers.mapTo(paramConditions) { modifier ->
                        ParamPattern(position, ParamCondition.ParamModifier(modifier))
                    }

                    when(val name = param.name){
                        is MetavarName -> {
                            paramConditions += ParamPattern(
                                position,
                                IsMetavar(MetavarAtom.create(name.metavarName), star = false)
                            )
                        }

                        is StarMetavarName -> {
                            paramConditions += ParamPattern(
                                position,
                                IsMetavar(MetavarAtom.create(name.metavarName), star = true)
                            )
                        }

                        is AnonymousName -> {}
                        is ConcreteName -> transformationFailed("a parameter name must be a metavariable")
                    }

                    val paramType = transformTypeName(param.type)
                    paramConditions += ParamPattern(position, ParamCondition.TypeIs(paramType))
                }

                is EllipsisArgumentPrefix -> {
                    idxIsConcrete = false
                    continue
                }

                else -> {
                    transformationFailed("a parameter must be a typed name or `...`")
                }
            }
        }

        val modifiers = pattern.modifiers.map { transformModifier(it) }

        val signature = SemgrepPatternAction.MethodSignature(
            methodName, ParamConstraint.Partial(paramConditions),
            returnType = returnTypePattern,
            modifiers = modifiers,
            enclosingClassMetavar = null,
            enclosingClassConstraints = emptyList(),
        )

        return SemgrepPatternActionList(
            listOf(signature) + bodyPattern.actions,
            hasEllipsisInTheEnd = bodyPattern.hasEllipsisInTheEnd,
            hasEllipsisInTheBeginning = false
        )
    }

    private fun transformModifier(modifier: Modifier): SignatureModifier = when (modifier) {
        is Annotation -> transformAnnotation(modifier)
    }

    private fun transformAnnotation(annotation: Annotation): SignatureModifier {
        val annotationType = transformTypeName(annotation.name)
        val args = methodArgumentsToPatternList(annotation.args)
        val annotationValue = transformAnnotationValue(args)
        return SignatureModifier(annotationType, annotationValue)
    }

    private fun transformAnnotationValue(args: List<SemgrepJavaPattern>): SignatureModifierValue {
        if (args.isEmpty()) return SignatureModifierValue.NoValue

        val nonEllipsisArgs = args.filterNot { it is EllipsisArgumentPrefix }
        if (nonEllipsisArgs.isEmpty()) return SignatureModifierValue.AnyValue

        if (nonEllipsisArgs.size > 1) {
            transformationFailed("an annotation with several arguments is not supported")
        }

        val arg = nonEllipsisArgs.first()
        if (arg !is NamedValue) {
            return tryExtractAnnotationParamValue(arg, paramName = "value")
        }

        val paramName = (arg.name as? ConcreteName)?.name
            ?: transformationFailed("the name of an annotation argument cannot be a metavariable")

        return tryExtractAnnotationParamValue(arg.value, paramName)
    }

    private fun tryExtractAnnotationParamValue(
        pattern: SemgrepJavaPattern,
        paramName: String
    ): SignatureModifierValue = when (pattern) {
        is StringLiteral -> {
            when (val value = pattern.content) {
                is MetavarName, is StarMetavarName -> {
                    transformationFailed("a string with a metavariable as an annotation argument is not supported")
                }

                is ConcreteName -> SignatureModifierValue.StringValue(paramName, value.name)
                is AnonymousName -> SignatureModifierValue.AnyValue
            }
        }

        is StringEllipsis -> {
            SignatureModifierValue.StringPattern(paramName, pattern = ".*")
        }

        is Metavar -> SignatureModifierValue.MetaVar(paramName, pattern.name)
        else -> {
            transformationFailed("an annotation argument must be a string or a metavariable")
        }
    }

    private class TransformationFailed(override val message: String) : Exception(message)
}
