local ControlStructure = {}

local function rnd(n)
    return math.random(1, n)
end

local function wrap(stmt)
    return { kind = "block", body = { stmt } }
end

local function wrapRepeat(stmt)
    return { kind = "repeat", body = { stmt }, condition = { kind = "boolean", value = true } }
end

local function rewriteStmtList(body)
    local out = {}
    local i = 1
    while i <= #body do
        local stmt = body[i]
        -- Skip wrapping for local declarations / local functions
        if stmt.kind == "local" or stmt.kind == "localfunction" then
            out[#out + 1] = stmt
            i = i + 1
        else
            local r = math.random(0, 7)
            if r < 6 then
                -- Most statements stay as-is
                out[#out + 1] = stmt
            else
                -- Occasionally wrap in do..end or repeat..until true
                if math.random(0, 1) == 0 then
                    out[#out + 1] = wrap(stmt)
                else
                    out[#out + 1] = wrapRepeat(stmt)
                end
            end
            i = i + 1
        end
    end
    return out
end

local function rewriteBinary(expr)
    if not expr or type(expr) ~= "table" then return expr end
    if expr.kind == "binary" then
        expr.left = rewriteBinary(expr.left)
        expr.right = rewriteBinary(expr.right)
        local op = expr.operator
        if op == "==" then
            return { kind = "unary", operator = "not",
                expression = { kind = "binary", operator = "~=", left = expr.left, right = expr.right } }
        elseif op == "~=" then
            return { kind = "unary", operator = "not",
                expression = { kind = "binary", operator = "==", left = expr.left, right = expr.right } }
        elseif op == ">=" then
            return { kind = "binary", operator = "or",
                left = { kind = "binary", operator = ">", left = expr.left, right = expr.right },
                right = { kind = "binary", operator = "==", left = expr.left, right = expr.right } }
        elseif op == "<=" then
            return { kind = "binary", operator = "or",
                left = { kind = "binary", operator = "<", left = expr.left, right = expr.right },
                right = { kind = "binary", operator = "==", left = expr.left, right = expr.right } }
        elseif op == "and" or op == "or" then
            return expr
        end
        return expr
    elseif expr.kind == "unary" then
        expr.expression = rewriteBinary(expr.expression)
        return expr
    elseif expr.kind == "group" then
        expr.expression = rewriteBinary(expr.expression)
        return expr
    elseif expr.kind == "index" then
        expr.object = rewriteBinary(expr.object)
        expr.key = rewriteBinary(expr.key)
        return expr
    elseif expr.kind == "call" or expr.kind == "methodcall" then
        if expr.callee then expr.callee = rewriteBinary(expr.callee) end
        if expr.object then expr.object = rewriteBinary(expr.object) end
        for i, a in ipairs(expr.arguments) do expr.arguments[i] = rewriteBinary(a) end
        return expr
    elseif expr.kind == "table" then
        for _, f in ipairs(expr.fields) do
            f.value = rewriteBinary(f.value)
            if f.key then f.key = rewriteBinary(f.key) end
        end
        return expr
    elseif expr.kind == "function" then
        expr.body = rewriteStmtList(expr.body)
        return expr
    end
    return expr
end

local function rewriteStmt(stmt)
    if stmt.kind == "block" then
        stmt.body = rewriteStmtList(stmt.body)
    elseif stmt.kind == "local" then
        for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteBinary(v) end
    elseif stmt.kind == "localfunction" then
        stmt.value = rewriteBinary(stmt.value)
    elseif stmt.kind == "assign" then
        for i, t in ipairs(stmt.targets) do stmt.targets[i] = rewriteBinary(t) end
        for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteBinary(v) end
    elseif stmt.kind == "callstatement" then
        stmt.expression = rewriteBinary(stmt.expression)
    elseif stmt.kind == "return" then
        for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteBinary(v) end
    elseif stmt.kind == "if" then
        for _, clause in ipairs(stmt.clauses) do
            clause.condition = rewriteBinary(clause.condition)
            clause.body = rewriteStmtList(clause.body)
        end
        if stmt.elseBody then stmt.elseBody = rewriteStmtList(stmt.elseBody) end
    elseif stmt.kind == "while" then
        stmt.condition = rewriteBinary(stmt.condition)
        stmt.body = rewriteStmtList(stmt.body)
    elseif stmt.kind == "repeat" then
        stmt.body = rewriteStmtList(stmt.body)
        stmt.condition = rewriteBinary(stmt.condition)
    elseif stmt.kind == "numericfor" then
        stmt.initial = rewriteBinary(stmt.initial)
        stmt.limit = rewriteBinary(stmt.limit)
        if stmt.step then stmt.step = rewriteBinary(stmt.step) end
        stmt.body = rewriteStmtList(stmt.body)
    elseif stmt.kind == "genericfor" then
        for i, v in ipairs(stmt.iterators) do stmt.iterators[i] = rewriteBinary(v) end
        stmt.body = rewriteStmtList(stmt.body)
    end
    return stmt
end

function ControlStructure.Rewrite(program)
    for i, stmt in ipairs(program) do
        program[i] = rewriteStmt(stmt)
    end
    return program
end

return ControlStructure
