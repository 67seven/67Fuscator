local BinaryTree = require("rewriters.binary_tree")

local GenericFlattener = {}

local created = 0

local function fixStatement(stmt)
    if stmt.kind == "local" then
        local targets = {}
        for i, name in ipairs(stmt.names) do
            targets[i] = { kind = "variable", name = name }
        end
        local values = stmt.values
        if #values == 0 then
            values = {}
            for i = 1, #stmt.names do
                values[i] = { kind = "nil" }
            end
        end
        return { kind = "assign", targets = targets, values = values }
    elseif stmt.kind == "localfunction" then
        return {
            kind = "assign",
            targets = { { kind = "variable", name = stmt.name } },
            values = { stmt.value }
        }
    end
    return stmt
end

local function collectLocals(body)
    local seen = {}
    local list = {}
    for _, stmt in ipairs(body) do
        if stmt.kind == "local" then
            for _, name in ipairs(stmt.names) do
                if not seen[name] then
                    seen[name] = true
                    list[#list + 1] = name
                end
            end
        elseif stmt.kind == "localfunction" then
            if not seen[stmt.name] then
                seen[stmt.name] = true
                list[#list + 1] = stmt.name
            end
        end
    end
    return list
end

-- Check whether a body contains a break/continue that would be mis-scoped
local function containsBreakOrContinue(body)
    for _, stmt in ipairs(body) do
        if stmt.kind == "break" or stmt.kind == "continue" then
            return true
        end
        if stmt.kind == "block" and containsBreakOrContinue(stmt.body) then
            return true
        end
        if stmt.kind == "if" then
            for _, clause in ipairs(stmt.clauses) do
                if containsBreakOrContinue(clause.body) then return true end
            end
            if stmt.elseBody and containsBreakOrContinue(stmt.elseBody) then return true end
        end
    end
    return false
end

-- Check whether a body contains a return (return exits the enclosing function, so flattening is safe only at function top level)
local function containsReturn(body)
    for _, stmt in ipairs(body) do
        if stmt.kind == "return" then
            return true
        end
        if stmt.kind == "block" and containsReturn(stmt.body) then
            return true
        end
        if stmt.kind == "if" then
            for _, clause in ipairs(stmt.clauses) do
                if containsReturn(clause.body) then return true end
            end
            if stmt.elseBody and containsReturn(stmt.elseBody) then return true end
        end
    end
    return false
end

local function emitBody(body)
    local parts = {}
    for _, s in ipairs(body) do
        parts[#parts + 1] = emitStmt(s)
    end
    return table.concat(parts, ";")
end

local function emitStmt(stmt)
    local k = stmt.kind
    if k == "block" then
        return "do " .. emitBody(stmt.body) .. " end"
    elseif k == "raw" then
        return stmt.code
    elseif k == "local" then
        local names = table.concat(stmt.names, ",")
        if #stmt.values > 0 then
            local vals = {}
            for _, v in ipairs(stmt.values) do vals[#vals + 1] = emitExpr(v) end
            return "local " .. names .. "=" .. table.concat(vals, ",")
        end
        return "local " .. names
    elseif k == "localfunction" then
        local params = table.concat(stmt.value.parameters, ",")
        return "local function " .. stmt.name .. "(" .. params .. ") " .. emitBody(stmt.value.body) .. " end"
    elseif k == "assign" then
        local targets = {}
        for _, t in ipairs(stmt.targets) do targets[#targets + 1] = emitExpr(t) end
        local vals = {}
        for _, v in ipairs(stmt.values) do vals[#vals + 1] = emitExpr(v) end
        return table.concat(targets, ",") .. "=" .. table.concat(vals, ",")
    elseif k == "callstatement" then
        return emitExpr(stmt.expression)
    elseif k == "return" then
        local vals = {}
        for _, v in ipairs(stmt.values) do vals[#vals + 1] = emitExpr(v) end
        return "return " .. table.concat(vals, ",")
    elseif k == "break" then
        return "break"
    elseif k == "continue" then
        return "goto continue"
    elseif k == "if" then
        local parts = {}
        for i, clause in ipairs(stmt.clauses) do
            local kw = (i == 1) and "if " or "elseif "
            parts[#parts + 1] = kw .. emitExpr(clause.condition) .. " then " .. emitBody(clause.body)
        end
        if stmt.elseBody then
            parts[#parts + 1] = "else " .. emitBody(stmt.elseBody)
        end
        parts[#parts + 1] = "end"
        return table.concat(parts, " ")
    elseif k == "while" then
        return "while " .. emitExpr(stmt.condition) .. " do " .. emitBody(stmt.body) .. " end"
    elseif k == "repeat" then
        return "repeat " .. emitBody(stmt.body) .. " until " .. emitExpr(stmt.condition)
    elseif k == "numericfor" then
        local step = stmt.step and ("," .. emitExpr(stmt.step)) or ""
        return "for " .. stmt.name .. "=" .. emitExpr(stmt.initial) .. "," .. emitExpr(stmt.limit) .. step .. " do " .. emitBody(stmt.body) .. " end"
    elseif k == "genericfor" then
        local names = table.concat(stmt.names, ",")
        local iters = {}
        for _, it in ipairs(stmt.iterators) do iters[#iters + 1] = emitExpr(it) end
        return "for " .. names .. " in " .. table.concat(iters, ",") .. " do " .. emitBody(stmt.body) .. " end"
    end
    return "-- unsupported stmt: " .. tostring(k)
end

local function emitExpr(expr)
    if not expr or type(expr) ~= "table" then return tostring(expr) end
    local k = expr.kind
    if k == "raw" then
        return expr.code
    elseif k == "number" then
        return tostring(expr.value)
    elseif k == "string" then
        return string.format("%q", expr.value)
    elseif k == "boolean" then
        return tostring(expr.value)
    elseif k == "nil" then
        return "nil"
    elseif k == "variable" then
        return expr.name
    elseif k == "group" then
        return "(" .. emitExpr(expr.expression) .. ")"
    elseif k == "unary" then
        return expr.operator .. "(" .. emitExpr(expr.expression) .. ")"
    elseif k == "binary" then
        return "(" .. emitExpr(expr.left) .. " " .. expr.operator .. " " .. emitExpr(expr.right) .. ")"
    elseif k == "index" then
        return emitExpr(expr.object) .. "[" .. emitExpr(expr.key) .. "]"
    elseif k == "call" then
        local args = {}
        for _, a in ipairs(expr.arguments) do args[#args + 1] = emitExpr(a) end
        return emitExpr(expr.callee) .. "(" .. table.concat(args, ",") .. ")"
    elseif k == "methodcall" then
        local args = {}
        for _, a in ipairs(expr.arguments) do args[#args + 1] = emitExpr(a) end
        return emitExpr(expr.object) .. ":" .. expr.method .. "(" .. table.concat(args, ",") .. ")"
    elseif k == "table" then
        local fields = {}
        for _, f in ipairs(expr.fields) do
            if f.kind == "keyed" then
                fields[#fields + 1] = "[" .. emitExpr(f.key) .. "]=" .. emitExpr(f.value)
            else
                fields[#fields + 1] = emitExpr(f.value)
            end
        end
        return "{" .. table.concat(fields, ",") .. "}"
    elseif k == "function" then
        local params = table.concat(expr.parameters, ",")
        return "function(" .. params .. ") " .. emitBody(expr.body) .. " end"
    end
    return "-- unsupported expr: " .. tostring(k)
end

-- The actual flattener
local function flattenBody(body)
    if #body < 2 then
        return body
    end

    if containsBreakOrContinue(body) or containsReturn(body) then
        return body
    end

    created = created + 1
    local stepVar = "step_" .. created

    local locals = collectLocals(body)

    local entries = {}
    for i, stmt in ipairs(body) do
        local fixed = fixStatement(stmt)
        entries[#entries + 1] = {
            enum = i - 1,
            body = emitStmt(fixed)
        }
    end
    entries[#entries + 1] = {
        enum = #body,
        body = "break"
    }

    local bst = BinaryTree.build(entries, stepVar)

    local localNames = { stepVar }
    for _, name in ipairs(locals) do
        localNames[#localNames + 1] = name
    end
    local localDecl = "local " .. table.concat(localNames, ",") .. "=0"
    local whileLoop = "while true do " .. bst .. "; " .. stepVar .. "=" .. stepVar .. "+1; end"

    return { { kind = "raw", code = localDecl .. "; " .. whileLoop } }
end

local function rewriteBlock(body)
    local newBody = {}
    for i, stmt in ipairs(body) do
        newBody[i] = rewriteStmt(stmt)
    end
    return flattenBody(newBody)
end

local function rewriteStmt(stmt)
    if stmt.kind == "block" then
        stmt.body = rewriteBlock(stmt.body)
    elseif stmt.kind == "if" then
        for _, clause in ipairs(stmt.clauses) do
            clause.body = rewriteBlock(clause.body)
        end
        if stmt.elseBody then stmt.elseBody = rewriteBlock(stmt.elseBody) end
    elseif stmt.kind == "while" then
        stmt.body = rewriteBlock(stmt.body)
    elseif stmt.kind == "repeat" then
        stmt.body = rewriteBlock(stmt.body)
    elseif stmt.kind == "numericfor" then
        stmt.body = rewriteBlock(stmt.body)
    elseif stmt.kind == "genericfor" then
        stmt.body = rewriteBlock(stmt.body)
    elseif stmt.kind == "localfunction" then
        if stmt.name ~= "Wrap" then
            stmt.value.body = rewriteBlock(stmt.value.body)
        end
    elseif stmt.kind == "assign" then
        for i, v in ipairs(stmt.values) do
            if v.kind == "function" then
                v.body = rewriteBlock(v.body)
            end
        end
    end
    return stmt
end

function GenericFlattener.Rewrite(program)
    return rewriteBlock(program)
end

return GenericFlattener
