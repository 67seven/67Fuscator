local BytecodeCompiler = {}

function BytecodeCompiler.Compile(program, ISA)
    local Lexer = require("lexer")
    local Parser = require("parser")

    local function newContext(parent)
        return {
            parent = parent,
            code = {},
            constants = {},
            constantMap = {},
            protos = {},
            upvalues = {},
            upvalueMap = {},
            locals = {},
            scopes = {},
            numParams = 0,
            top = 0,
            maxReg = 0,
            breakTargets = {},
            continueTargets = {},
        }
    end

    local function ensure(ctx, count)
        if count > ctx.top then
            ctx.top = count
            ctx.maxReg = math.max(ctx.maxReg, ctx.top)
        end
    end

    local function alloc(ctx, n)
        n = n or 1
        local s = ctx.top
        ensure(ctx, s + n)
        return s
    end

    local function constant(ctx, val)
        local key = type(val) .. ":" .. tostring(val)
        if ctx.constantMap[key] then return ctx.constantMap[key] end
        ctx.constants[#ctx.constants + 1] = val
        local idx = #ctx.constants
        ctx.constantMap[key] = idx
        return idx
    end

    local function emit(ctx, op, a, b, c)
        ctx.code[#ctx.code + 1] = { op = op, a = a or 0, b = b or 0, c = c or 0 }
        return #ctx.code
    end

    local function emitPrep(ctx)
        emit(ctx, ISA.OP_PREP_ENV, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_TOP, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_LUPVALS, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_VARARG, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_PCOUNT, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_STACK, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_ARGS, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_CONSTS, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_PROTOS, 0, 0, 0)
        emit(ctx, ISA.OP_PREP_PARAMS, ctx.numParams, 0, 0)
        emit(ctx, ISA.OP_PREP_STACKARGS, ctx.numParams, 0, 0)
        emit(ctx, ISA.OP_PREP_VARARGSIZE, ctx.numParams, 0, 0)
    end

    local function emitCall(ctx, callBase, argCount, retCount)
        local b = argCount
        local c = retCount
        local variant
        if b > 2 and c > 2 then variant = ISA.OP_CALL_GENERAL
        elseif b == 2 and c > 2 then variant = ISA.OP_CALL_B2
        elseif b == 1 and c > 2 then variant = ISA.OP_CALL_B1
        elseif b > 2 and c == 1 then variant = ISA.OP_CALL_C1
        elseif b == 2 and c == 1 then variant = ISA.OP_CALL_B2C1
        elseif b == 1 and c == 1 then variant = ISA.OP_CALL_B1C1
        elseif b > 2 and c == 2 then variant = ISA.OP_CALL_C2
        elseif b == 2 and c == 2 then variant = ISA.OP_CALL_B2C2
        elseif b == 1 and c == 2 then variant = ISA.OP_CALL_B1C2
        else variant = ISA.OP_CALL_GENERAL end
        emit(ctx, variant, callBase, b, c)
    end

    local function emitReturn(ctx, base, count)
        local b = count
        local variant
        if b > 2 then variant = ISA.OP_RETURN_GENERAL
        elseif b == 2 then variant = ISA.OP_RETURN_B2
        elseif b == 1 then variant = ISA.OP_RETURN_B1
        else variant = ISA.OP_RETURN_GENERAL end
        emit(ctx, variant, base, b, 0)
    end

    local function enterScope(ctx)
        ctx.scopes[#ctx.scopes + 1] = { base = ctx.top, localCount = #ctx.locals }
        return #ctx.scopes
    end

    local function leaveScope(ctx)
        local scope = ctx.scopes[#ctx.scopes]
        for i = #ctx.locals, scope.localCount + 1, -1 do
            emit(ctx, ISA.OP_CLOSE, ctx.locals[i].reg)
            ctx.locals[i] = nil
        end
        ctx.top = scope.base
        ctx.scopes[#ctx.scopes] = nil
    end

    local function resolve(ctx, name)
        for i = #ctx.locals, 1, -1 do
            if ctx.locals[i].name == name then return { scope = "local", reg = ctx.locals[i].reg } end
        end
        if ctx.parent then
            local p = resolve(ctx.parent, name)
            if p.scope ~= "global" then
                local isLocal = (p.scope == "local")
                local pIdx = isLocal and p.reg or p.index
                local key = (isLocal and "L" or "U") .. pIdx
                local idx = ctx.upvalueMap[key]
                if not idx then
                    idx = #ctx.upvalues + 1
                    ctx.upvalueMap[key] = idx
                    ctx.upvalues[idx] = { isLocal = isLocal, index = pIdx }
                end
                return { scope = "upvalue", index = idx }
            end
        end
        return { scope = "global", name = name }
    end

    local compileExpression, compileMultiExpression, compileBlock, compileStatement

    compileExpression = function(ctx, expr, dst)
        local savedTop = ctx.top
        ensure(ctx, dst + 1)
        local k = expr.kind
        if k == "raw" then
            -- Re-parse the raw code and compile it as a statement
            -- (raw nodes are always expressions here, so we wrap in return)
            local tokens = Lexer.Tokenize("return " .. expr.code)
            local subAst = Parser.Parse(tokens)
            if subAst[1] and subAst[1].kind == "return" and subAst[1].values[1] then
                compileExpression(ctx, subAst[1].values[1], dst)
            end
        elseif k == "group" then
            compileExpression(ctx, expr.expression, dst)
        elseif k == "number" or k == "string" then
            emit(ctx, ISA.OP_LOADK, dst, constant(ctx, expr.value))
        elseif k == "boolean" then
            emit(ctx, ISA.OP_LOADBOOL, dst, expr.value and 1 or 0)
        elseif k == "nil" then
            emit(ctx, ISA.OP_LOADNIL, dst)
        elseif k == "variable" then
            local v = resolve(ctx, expr.name)
            if v.scope == "local" then emit(ctx, ISA.OP_MOVE, dst, v.reg)
            elseif v.scope == "upvalue" then emit(ctx, ISA.OP_GETUPVAL, dst, v.index)
            else emit(ctx, ISA.OP_GETGLOBAL, dst, constant(ctx, v.name)) end
        elseif k == "index" then
            local obj = alloc(ctx)
            compileExpression(ctx, expr.object, obj)
            local key = alloc(ctx)
            compileExpression(ctx, expr.key, key)
            emit(ctx, ISA.OP_GETTABLE, dst, obj, key)
        elseif k == "unary" then
            local r = alloc(ctx)
            compileExpression(ctx, expr.expression, r)
            local op = (expr.operator == "not" and ISA.OP_NOT) or (expr.operator == "-" and ISA.OP_UNM) or ISA.OP_LEN
            emit(ctx, op, dst, r)
        elseif k == "binary" then
            if expr.operator == "and" or expr.operator == "or" then
                compileExpression(ctx, expr.left, dst)
                local jmp = emit(ctx, expr.operator == "and" and ISA.OP_JUMPIFNOT or ISA.OP_JUMPIF, dst, 0)
                compileExpression(ctx, expr.right, dst)
                ctx.code[jmp].b = #ctx.code + 1
            else
                local l = alloc(ctx)
                compileExpression(ctx, expr.left, l)
                local r = alloc(ctx)
                compileExpression(ctx, expr.right, r)
                local opMap = {
                    ["+"] = ISA.OP_ADD, ["-"] = ISA.OP_SUB, ["*"] = ISA.OP_MUL, ["/"] = ISA.OP_DIV,
                    ["//"] = ISA.OP_IDIV, ["%"] = ISA.OP_MOD, ["^"] = ISA.OP_POW, [".."] = ISA.OP_CONCAT,
                    ["=="] = ISA.OP_EQ, ["<"] = ISA.OP_LT, ["<="] = ISA.OP_LE
                }
                if opMap[expr.operator] then
                    emit(ctx, opMap[expr.operator], dst, l, r)
                elseif expr.operator == ">" then
                    emit(ctx, ISA.OP_LT, dst, r, l)
                elseif expr.operator == ">=" then
                    emit(ctx, ISA.OP_LE, dst, r, l)
                elseif expr.operator == "~=" then
                    emit(ctx, ISA.OP_EQ, dst, l, r)
                    emit(ctx, ISA.OP_NOT, dst, dst)
                end
            end
        elseif k == "table" then
            emit(ctx, ISA.OP_NEWTABLE, dst)
            local arrayIndex = 1
            for _, field in ipairs(expr.fields) do
                if field.kind == "keyed" then
                    local kr = alloc(ctx)
                    compileExpression(ctx, field.key, kr)
                    local vr = alloc(ctx)
                    compileExpression(ctx, field.value, vr)
                    emit(ctx, ISA.OP_SETTABLE, dst, kr, vr)
                else
                    local kr = alloc(ctx)
                    emit(ctx, ISA.OP_LOADK, kr, constant(ctx, arrayIndex))
                    local vr = alloc(ctx)
                    compileExpression(ctx, field.value, vr)
                    emit(ctx, ISA.OP_SETTABLE, dst, kr, vr)
                    arrayIndex = arrayIndex + 1
                end
            end
        elseif k == "function" then
            local child = newContext(ctx)
            child.numParams = #expr.parameters
            for _, p in ipairs(expr.parameters) do
                local r = alloc(child)
                child.locals[#child.locals + 1] = { name = p, reg = r }
            end
            emitPrep(child)
            compileBlock(child, expr.body, true)
            emitReturn(child, 0, 0)
            ctx.protos[#ctx.protos + 1] = child
            emit(ctx, ISA.OP_CLOSURE, dst, #ctx.protos, 0)
        elseif k == "call" or k == "methodcall" then
            local isMethod = (k == "methodcall")
            local extra = isMethod and 1 or 0
            local callBase = alloc(ctx, 1 + extra + #expr.arguments)
            if isMethod then
                compileExpression(ctx, expr.object, callBase + 1)
                local kr = alloc(ctx)
                emit(ctx, ISA.OP_LOADK, kr, constant(ctx, expr.method))
                emit(ctx, ISA.OP_GETTABLE, callBase, callBase + 1, kr)
            else
                compileExpression(ctx, expr.callee, callBase)
            end
            for idx, arg in ipairs(expr.arguments) do
                compileExpression(ctx, arg, callBase + extra + idx)
            end
            emitCall(ctx, callBase, extra + #expr.arguments, 1)
            if callBase ~= dst then
                emit(ctx, ISA.OP_MOVE, dst, callBase)
            end
        end
        ctx.top = savedTop
    end

    compileMultiExpression = function(ctx, expr, dstStart, dstCount)
        local savedTop = ctx.top
        ensure(ctx, dstStart + dstCount)
        if (expr.kind == "call" or expr.kind == "methodcall") and dstCount > 1 then
            local isMethod = (expr.kind == "methodcall")
            local extra = isMethod and 1 or 0
            local callBase = alloc(ctx, 1 + extra + #expr.arguments)
            if isMethod then
                compileExpression(ctx, expr.object, callBase + 1)
                local kr = alloc(ctx)
                emit(ctx, ISA.OP_LOADK, kr, constant(ctx, expr.method))
                emit(ctx, ISA.OP_GETTABLE, callBase, callBase + 1, kr)
            else
                compileExpression(ctx, expr.callee, callBase)
            end
            for idx, arg in ipairs(expr.arguments) do
                compileExpression(ctx, arg, callBase + extra + idx)
            end
            emitCall(ctx, callBase, extra + #expr.arguments, dstCount)
            for i = 0, dstCount - 1 do
                if callBase + i ~= dstStart + i then
                    emit(ctx, ISA.OP_MOVE, dstStart + i, callBase + i)
                end
            end
        else
            compileExpression(ctx, expr, dstStart)
            for i = 1, dstCount - 1 do
                emit(ctx, ISA.OP_LOADNIL, dstStart + i)
            end
        end
        ctx.top = savedTop
    end

    compileStatement = function(ctx, stmt)
        local k = stmt.kind
        if k == "raw" then
            local tokens = Lexer.Tokenize(stmt.code)
            local subAst = Parser.Parse(tokens)
            for _, s in ipairs(subAst) do
                compileStatement(ctx, s)
            end
        elseif k == "block" then
            compileBlock(ctx, stmt.body, true)
        elseif k == "break" then
            local jmp = emit(ctx, ISA.OP_JUMP, 0)
            if #ctx.breakTargets > 0 then
                table.insert(ctx.breakTargets[#ctx.breakTargets], jmp)
            end
        elseif k == "continue" then
            local jmp = emit(ctx, ISA.OP_JUMP, 0)
            if #ctx.continueTargets > 0 then
                table.insert(ctx.continueTargets[#ctx.continueTargets], jmp)
            end
        elseif k == "local" then
            local vals = {}
            for i = 1, #stmt.names do
                vals[i] = alloc(ctx)
            end
            local vi = 1
            local multiUsed = false
            while vi <= #stmt.values do
                local v = stmt.values[vi]
                local remainingNames = #stmt.names - vi + 1
                if vi == #stmt.values and remainingNames > 1 and (v.kind == "call" or v.kind == "methodcall") then
                    compileMultiExpression(ctx, v, vals[vi], remainingNames)
                    multiUsed = true
                    vi = vi + 1
                else
                    compileExpression(ctx, v, vals[vi])
                    vi = vi + 1
                end
            end
            if not multiUsed then
                for i = #stmt.values + 1, #stmt.names do
                    emit(ctx, ISA.OP_LOADNIL, vals[i])
                end
            end
            for i, name in ipairs(stmt.names) do
                ctx.locals[#ctx.locals + 1] = { name = name, reg = vals[i] }
            end
        elseif k == "localfunction" then
            local r = alloc(ctx)
            ctx.locals[#ctx.locals + 1] = { name = stmt.name, reg = r }
            compileExpression(ctx, stmt.value, r)
        elseif k == "assign" then
            local savedTop = ctx.top
            local vals = {}
            for i = 1, math.max(#stmt.targets, #stmt.values) do
                vals[i] = alloc(ctx)
            end
            local vi = 1
            local multiUsed = false
            while vi <= #stmt.values do
                local v = stmt.values[vi]
                local remainingTargets = #stmt.targets - vi + 1
                if vi == #stmt.values and remainingTargets > 1 and (v.kind == "call" or v.kind == "methodcall") then
                    compileMultiExpression(ctx, v, vals[vi], remainingTargets)
                    multiUsed = true
                    vi = vi + 1
                else
                    compileExpression(ctx, v, vals[vi])
                    vi = vi + 1
                end
            end
            if not multiUsed then
                for i = #stmt.values + 1, #stmt.targets do
                    emit(ctx, ISA.OP_LOADNIL, vals[i])
                end
            end
            for i, t in ipairs(stmt.targets) do
                local valReg = vals[i]
                if t.kind == "variable" then
                    local v = resolve(ctx, t.name)
                    if v.scope == "local" then emit(ctx, ISA.OP_MOVE, v.reg, valReg)
                    elseif v.scope == "upvalue" then emit(ctx, ISA.OP_SETUPVAL, v.index, valReg)
                    else emit(ctx, ISA.OP_SETGLOBAL, valReg, constant(ctx, v.name)) end
                elseif t.kind == "index" then
                    local obj = alloc(ctx)
                    compileExpression(ctx, t.object, obj)
                    local key = alloc(ctx)
                    compileExpression(ctx, t.key, key)
                    emit(ctx, ISA.OP_SETTABLE, obj, key, valReg)
                end
            end
            ctx.top = savedTop
        elseif k == "callstatement" then
            local savedTop = ctx.top
            local r = alloc(ctx)
            compileExpression(ctx, stmt.expression, r)
            ctx.top = savedTop
        elseif k == "return" then
            local savedTop = ctx.top
            local n = math.max(1, #stmt.values)
            local base = alloc(ctx, n)
            local vi = 1
            while vi <= #stmt.values do
                local v = stmt.values[vi]
                local remaining = #stmt.values - vi + 1
                if vi == #stmt.values and remaining > 1 and (v.kind == "call" or v.kind == "methodcall") then
                    compileMultiExpression(ctx, v, base + vi - 1, remaining)
                    vi = vi + 1
                else
                    compileExpression(ctx, v, base + vi - 1)
                    vi = vi + 1
                end
            end
            emitReturn(ctx, base, #stmt.values)
            ctx.top = savedTop
        elseif k == "if" then
            local exits = {}
            for _, clause in ipairs(stmt.clauses) do
                local savedTop = ctx.top
                local condR = alloc(ctx)
                compileExpression(ctx, clause.condition, condR)
                local jmp = emit(ctx, ISA.OP_JUMPIFNOT, condR, 0)
                ctx.top = savedTop
                compileBlock(ctx, clause.body, true)
                exits[#exits + 1] = emit(ctx, ISA.OP_JUMP, 0)
                ctx.code[jmp].b = #ctx.code + 1
            end
            if stmt.elseBody then compileBlock(ctx, stmt.elseBody, true) end
            for _, ex in ipairs(exits) do ctx.code[ex].a = #ctx.code + 1 end
        elseif k == "while" then
            local top = #ctx.code + 1
            local savedTop = ctx.top
            local condR = alloc(ctx)
            compileExpression(ctx, stmt.condition, condR)
            local exitJmp = emit(ctx, ISA.OP_JUMPIFNOT, condR, 0)
            ctx.top = savedTop
            table.insert(ctx.breakTargets, {})
            table.insert(ctx.continueTargets, {})
            compileBlock(ctx, stmt.body, true)
            local breaks = table.remove(ctx.breakTargets)
            local continues = table.remove(ctx.continueTargets)
            for _, jmp in ipairs(continues) do ctx.code[jmp].a = top end
            emit(ctx, ISA.OP_JUMP, top)
            local afterLoop = #ctx.code + 1
            ctx.code[exitJmp].b = afterLoop
            for _, jmp in ipairs(breaks) do ctx.code[jmp].a = afterLoop end
        elseif k == "repeat" then
            local top = #ctx.code + 1
            enterScope(ctx)
            table.insert(ctx.breakTargets, {})
            table.insert(ctx.continueTargets, {})
            for _, s in ipairs(stmt.body) do compileStatement(ctx, s) end
            local continues = table.remove(ctx.continueTargets)
            local breaks = table.remove(ctx.breakTargets)
            local condR = alloc(ctx)
            compileExpression(ctx, stmt.condition, condR)
            emit(ctx, ISA.OP_JUMPIFNOT, condR, top)
            local afterLoop = #ctx.code + 1
            for _, jmp in ipairs(continues) do ctx.code[jmp].a = top end
            for _, jmp in ipairs(breaks) do ctx.code[jmp].a = afterLoop end
            leaveScope(ctx)
        elseif k == "numericfor" then
            local savedTop = ctx.top
            local base = alloc(ctx, 4)
            compileExpression(ctx, stmt.initial, base)
            compileExpression(ctx, stmt.limit, base + 1)
            if stmt.step then compileExpression(ctx, stmt.step, base + 2) else emit(ctx, ISA.OP_LOADK, base + 2, constant(ctx, 1)) end
            enterScope(ctx)
            ctx.locals[#ctx.locals + 1] = { name = stmt.name, reg = base + 3 }
            emit(ctx, ISA.OP_MOVE, base + 3, base)
            local top = #ctx.code + 1
            local cmp = alloc(ctx)
            emit(ctx, ISA.OP_LE, cmp, base + 3, base + 1)
            local exitJmp = emit(ctx, ISA.OP_JUMPIFNOT, cmp, 0)
            table.insert(ctx.breakTargets, {})
            table.insert(ctx.continueTargets, {})
            compileBlock(ctx, stmt.body, true)
            local breaks = table.remove(ctx.breakTargets)
            local continues = table.remove(ctx.continueTargets)
            local continueTarget = #ctx.code + 1
            for _, jmp in ipairs(continues) do ctx.code[jmp].a = continueTarget end
            emit(ctx, ISA.OP_ADD, base + 3, base + 3, base + 2)
            emit(ctx, ISA.OP_JUMP, top)
            local afterLoop = #ctx.code + 1
            ctx.code[exitJmp].b = afterLoop
            for _, jmp in ipairs(breaks) do ctx.code[jmp].a = afterLoop end
            leaveScope(ctx)
            ctx.top = savedTop
        elseif k == "genericfor" then
            local savedTop = ctx.top
            local base = alloc(ctx, 3)
            local it = stmt.iterators[1]
            if it.kind == "call" then
                local callBase = alloc(ctx, 1 + #it.arguments)
                compileExpression(ctx, it.callee, callBase)
                for idx, arg in ipairs(it.arguments) do
                    compileExpression(ctx, arg, callBase + idx)
                end
                emitCall(ctx, callBase, #it.arguments, 3)
                emit(ctx, ISA.OP_MOVE, base, callBase)
                emit(ctx, ISA.OP_MOVE, base + 1, callBase + 1)
                emit(ctx, ISA.OP_MOVE, base + 2, callBase + 2)
            else
                compileExpression(ctx, stmt.iterators[1], base)
                if stmt.iterators[2] then
                    compileExpression(ctx, stmt.iterators[2], base + 1)
                else
                    emit(ctx, ISA.OP_LOADNIL, base + 1)
                end
                if stmt.iterators[3] then
                    compileExpression(ctx, stmt.iterators[3], base + 2)
                else
                    emit(ctx, ISA.OP_LOADNIL, base + 2)
                end
            end
            enterScope(ctx)
            local regs = {}
            for _, name in ipairs(stmt.names) do
                local r = alloc(ctx)
                regs[#regs + 1] = r
                ctx.locals[#ctx.locals + 1] = { name = name, reg = r }
            end
            local loopTop = #ctx.code + 1
            local callBase = alloc(ctx, 3 + #stmt.names)
            emit(ctx, ISA.OP_MOVE, callBase, base)
            emit(ctx, ISA.OP_MOVE, callBase + 1, base + 1)
            emit(ctx, ISA.OP_MOVE, callBase + 2, base + 2)
            emitCall(ctx, callBase, 2, #stmt.names)
            emit(ctx, ISA.OP_MOVE, base + 2, callBase)
            local exitJmp = emit(ctx, ISA.OP_JUMPIFNOT, callBase, 0)
            for i, r in ipairs(regs) do
                emit(ctx, ISA.OP_MOVE, r, callBase + i - 1)
            end
            table.insert(ctx.breakTargets, {})
            table.insert(ctx.continueTargets, {})
            compileBlock(ctx, stmt.body, true)
            local breaks = table.remove(ctx.breakTargets)
            local continues = table.remove(ctx.continueTargets)
            for _, jmp in ipairs(continues) do ctx.code[jmp].a = loopTop end
            emit(ctx, ISA.OP_JUMP, loopTop)
            local afterLoop = #ctx.code + 1
            ctx.code[exitJmp].b = afterLoop
            for _, jmp in ipairs(breaks) do ctx.code[jmp].a = afterLoop end
            leaveScope(ctx)
            ctx.top = savedTop
        end
    end

    compileBlock = function(ctx, body, scoped)
        if scoped then enterScope(ctx) end
        for _, s in ipairs(body) do compileStatement(ctx, s) end
        if scoped then leaveScope(ctx) end
    end

    local root = newContext(nil)
    emitPrep(root)
    compileBlock(root, program, true)
    emit(root, ISA.OP_HALT)
    return root
end

return BytecodeCompiler
