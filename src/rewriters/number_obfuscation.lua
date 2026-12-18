local BinaryTree = require("rewriters.binary_tree")

local NumberObfuscation = {}

local function obfuscateNumber(d, force)
    if type(d) ~= "number" or d ~= math.floor(d) or d <= 0 then
        return nil
    end
    if not force and math.random(1, 6) ~= 2 then
        return nil
    end

    local iterations = math.random(4, 12)
    local chain = {}
    local current = d
    local seen = {}
    seen[current] = true

    for i = 1, iterations do
        local add = math.random(0, 1) == 0
        local offset = math.random(1, 99999)
        if add then
            current = current - offset
        else
            current = current + offset
        end
        if seen[current] then break end
        seen[current] = true
        chain[#chain + 1] = {
            isAdd = add,
            enum = current,
            offset = offset
        }
    end

    -- Reverse the chain
    local reversed = {}
    for i = #chain, 1, -1 do
        reversed[#reversed + 1] = chain[i]
    end

    -- Build BST entries
    local entries = {}
    for i, step in ipairs(reversed) do
        local op = step.isAdd and "Enum=Enum+" or "Enum=Enum-"
        local body = op .. step.offset .. "; iterations=iterations+1"
        entries[#entries + 1] = {
            enum = step.enum,
            body = body
        }
    end

    local bst = BinaryTree.build(entries, "Enum")

    -- Build the anonymous function wrapper
    local fn = "(function(Enum) local iterations=0; while true do "
        .. bst
        .. "; if iterations==" .. #reversed .. " then break end end; return Enum end)("
        .. current .. ")"

    return fn
end

local function rewriteExpr(expr, force)
    if not expr or type(expr) ~= "table" then return expr end
    local k = expr.kind
    if k == "number" then
        local obf = obfuscateNumber(expr.value, force)
        if obf then
            return { kind = "raw", code = obf }
        end
        return expr
    elseif k == "unary" then
        expr.expression = rewriteExpr(expr.expression, force)
        return expr
    elseif k == "binary" then
        expr.left = rewriteExpr(expr.left, force)
        expr.right = rewriteExpr(expr.right, force)
        return expr
    elseif k == "group" then
        expr.expression = rewriteExpr(expr.expression, force)
        return expr
    elseif k == "index" then
        expr.object = rewriteExpr(expr.object, force)
        expr.key = rewriteExpr(expr.key, force)
        return expr
    elseif k == "call" or k == "methodcall" then
        if expr.callee then expr.callee = rewriteExpr(expr.callee, force) end
        if expr.object then expr.object = rewriteExpr(expr.object, force) end
        for i, a in ipairs(expr.arguments) do
            expr.arguments[i] = rewriteExpr(a, force)
        end
        return expr
    elseif k == "table" then
        for _, f in ipairs(expr.fields) do
            f.value = rewriteExpr(f.value, force)
            if f.key then f.key = rewriteExpr(f.key, force) end
        end
        return expr
    elseif k == "function" then
        expr.body = rewriteBlock(expr.body, force)
        return expr
    end
    return expr
end

local function rewriteBlock(body, force)
    local newBody = {}
    for i, stmt in ipairs(body) do
        newBody[i] = rewriteStmt(stmt, force)
    end
    return newBody
end

local function rewriteStmt(stmt, force)
    if stmt.kind == "block" then
        stmt.body = rewriteBlock(stmt.body, force)
    elseif stmt.kind == "local" then
        if stmt.names[1] ~= "tab" then
            for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteExpr(v, force) end
        end
    elseif stmt.kind == "localfunction" then
        if stmt.name ~= "Wrap" then
            stmt.value.body = rewriteBlock(stmt.value.body, force)
        end
    elseif stmt.kind == "assign" then
        if stmt.targets[1].kind ~= "variable" or stmt.targets[1].name ~= "Wrap" then
            for i, t in ipairs(stmt.targets) do stmt.targets[i] = rewriteExpr(t, force) end
            for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteExpr(v, force) end
        end
    elseif stmt.kind == "callstatement" then
        stmt.expression = rewriteExpr(stmt.expression, force)
    elseif stmt.kind == "return" then
        for i, v in ipairs(stmt.values) do stmt.values[i] = rewriteExpr(v, force) end
    elseif stmt.kind == "if" then
        for _, clause in ipairs(stmt.clauses) do
            clause.condition = rewriteExpr(clause.condition, force)
            clause.body = rewriteBlock(clause.body, force)
        end
        if stmt.elseBody then stmt.elseBody = rewriteBlock(stmt.elseBody, force) end
    elseif stmt.kind == "while" then
        stmt.condition = rewriteExpr(stmt.condition, force)
        stmt.body = rewriteBlock(stmt.body, force)
    elseif stmt.kind == "repeat" then
        stmt.body = rewriteBlock(stmt.body, force)
        stmt.condition = rewriteExpr(stmt.condition, force)
    elseif stmt.kind == "numericfor" then
        stmt.initial = rewriteExpr(stmt.initial, force)
        stmt.limit = rewriteExpr(stmt.limit, force)
        if stmt.step then stmt.step = rewriteExpr(stmt.step, force) end
        stmt.body = rewriteBlock(stmt.body, force)
    elseif stmt.kind == "genericfor" then
        for i, v in ipairs(stmt.iterators) do stmt.iterators[i] = rewriteExpr(v, force) end
        stmt.body = rewriteBlock(stmt.body, force)
    end
    return stmt
end

function NumberObfuscation.Rewrite(program)
    return rewriteBlock(program, false)
end

return NumberObfuscation
