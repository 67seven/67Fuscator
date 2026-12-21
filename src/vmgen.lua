local Lexer = require("lexer")
local Parser = require("parser")
local AstOptimizer = require("ast_optimizer")
local ControlStructure = require("rewriters.control_structure")
local CFRewriter = require("rewriters.cf_rewriter")
local GenericFlattener = require("rewriters.generic_flattener")
local BytecodeCompiler = require("compiler")
local BytecodeOptimizer = require("bytecode_optimizer")
local ProtoSerializer = require("serializer")
local Minifier = require("minifier")

local VMGen = {}

local B36_CHARS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"

local function toBase36(n)
    if n == 0 then return "0" end
    local s = ""
    while n > 0 do
        local rem = n % 36
        s = B36_CHARS:sub(rem + 1, rem + 1) .. s
        n = math.floor(n / 36)
    end
    return s
end

local function lzwCompressUppercase(str)
    if #str == 0 then return "" end
    local dict = {}
    for i = 0, 255 do dict[string.char(i)] = i end
    local dictSize = 256
    local w = ""
    local codes = {}
    for i = 1, #str do
        local c = str:sub(i, i)
        local wc = w .. c
        if dict[wc] then
            w = wc
        else
            table.insert(codes, dict[w])
            dict[wc] = dictSize
            dictSize = dictSize + 1
            w = c
        end
    end
    if w ~= "" then table.insert(codes, dict[w]) end
    local out = {}
    for _, code in ipairs(codes) do
        local b36 = toBase36(code)
        local len36 = toBase36(#b36)
        table.insert(out, len36 .. b36)
    end
    return table.concat(out):upper()
end

local function generateCFF(blocks, stateVar, mode, obf, poolInit)
    local count = #blocks
    local function bxor(a, b)
        local r, p = 0, 1
        while a > 0 or b > 0 do
            local ra, rb = a % 2, b % 2
            if ra ~= rb then r = r + p end
            a, b, p = (a - ra) / 2, (b - rb) / 2, p * 2
        end
        return r
    end
    local function adv(i)
        local n = i + 1
        if not obf then return stateVar .. "=" .. n end
        local function rnd() return math.random(100000, 3500000) end
        local function chainStr(ops)
            local s = "bi(" .. ops[1] .. "," .. ops[2] .. ")"
            for k = 3, #ops do s = "bi(" .. s .. "," .. ops[k] .. ")" end
            return s
        end
        local function foldOf(ops)
            local x = ops[1]
            for k = 2, #ops do x = bxor(x, ops[k]) end
            return x
        end
        local v = math.random(1, 5)
        if v == 1 then
            local depth = math.random(4, 5)
            local ops = {}
            local X
            repeat
                for k = 1, depth do ops[k] = rnd() end
                X = foldOf(ops)
            until X > n
            local K = X - n
            local decoy = (math.random(0, 2) == 0) and " local bf=y" or ""
            if math.random(0, 2) ~= 0 then
                return stateVar .. "=(" .. chainStr(ops) .. ")-" .. K .. decoy
            end
            return stateVar .. "=" .. chainStr(ops) .. "-" .. K .. decoy
        elseif v == 2 then
            local depth = math.random(4, 5)
            local ops = {}
            local x
            repeat
                for k = 1, depth - 1 do ops[k] = rnd() end
                x = ops[1]
                for k = 2, depth - 1 do x = bxor(x, ops[k]) end
                ops[depth] = bxor(n, x)
            until ops[depth] >= 100000
            if math.random(0, 1) == 0 then
                return stateVar .. "=(" .. chainStr(ops) .. ")"
            end
            return stateVar .. "=" .. chainStr(ops)
        elseif v == 3 then
            local A, B, C, D, E
            repeat
                A = math.random(200000, 3500000)
                B = math.random(100000, A - 1)
                C = rnd()
                D = rnd()
                E = bxor(n, bxor(bxor(A - B, C), D))
            until E >= 100000
            local ops = { "(" .. A .. ")-" .. B, C, D, E }
            if math.random(0, 1) == 0 then
                return stateVar .. "=(" .. chainStr(ops) .. ")"
            end
            return stateVar .. "=" .. chainStr(ops)
        elseif v == 4 then
            local ops = { rnd(), rnd(), rnd(), rnd() }
            local X = foldOf(ops)
            local K1 = math.random(1, 100000)
            local K2 = math.random(1, 100000)
            while X - n - K1 - K2 <= 0 do
                ops = { rnd(), rnd(), rnd(), rnd() }
                X = foldOf(ops)
            end
            local K3 = X - n - K1 - K2
            return stateVar .. "=(((" .. chainStr(ops) .. ")-" .. K1 .. ")-" .. K2 .. ")-" .. K3
        else
            local ops = { rnd(), rnd(), rnd(), rnd() }
            local X = foldOf(ops)
            local K1 = math.random(1, 100000)
            while X - n - K1 <= 0 do
                ops = { rnd(), rnd(), rnd(), rnd() }
                X = foldOf(ops)
            end
            local K2 = X - n - K1
            return stateVar .. "=((" .. chainStr(ops) .. ")-" .. K1 .. ")-" .. K2
        end
    end
    local function leaf(i)
        local body = blocks[i + 1]
        if i == count - 1 then
            if mode == "outer" then
                return "if " .. stateVar .. "<=" .. i .. " then " .. body .. " else if true then break end end"
            end
            return "if " .. stateVar .. "<=" .. i .. " then " .. adv(i) .. " " .. body .. " else break end"
        end
        if mode == "outer" then return body end
        return adv(i) .. " " .. body
    end
    local function build(lo, hi)
        if lo == hi then
            return leaf(lo)
        end
        if hi - lo == 1 then
            if mode ~= "outer" and hi == count - 1 and math.random(0, 2) == 0 then
                return "if " .. stateVar .. "==" .. lo .. " then " .. leaf(lo) .. " else " .. leaf(hi) .. " end"
            end
            if lo % 2 == 0 then
                return "if " .. stateVar .. "<=" .. lo .. " then " .. leaf(lo) .. " else " .. leaf(hi) .. " end"
            else
                return "if " .. stateVar .. ">" .. lo .. " then " .. leaf(hi) .. " else " .. leaf(lo) .. " end"
            end
        end
        if hi - lo <= 3 and (lo == 0 and hi == 2 or math.random(0, 1) == 0) then
            if hi == count - 1 and math.random(0, 2) == 0 then
                return "if " .. stateVar .. ">=" .. hi .. " then " .. leaf(hi) .. " else " .. build(lo, hi - 1) .. " end"
            end
            return "if " .. stateVar .. "<=" .. lo .. " then " .. leaf(lo) .. " else " .. build(lo + 1, hi) .. " end"
        end
        local mid = math.floor((lo + hi) / 2)
        local flavor = (lo * 7 + hi) % 4
        if flavor == 0 or flavor == 1 then
            return "if " .. stateVar .. "<=" .. mid .. " then " .. build(lo, mid) .. " else " .. build(mid + 1, hi) .. " end"
        elseif flavor == 2 then
            return "if " .. stateVar .. ">" .. mid .. " then " .. build(mid + 1, hi) .. " else " .. build(lo, mid) .. " end"
        else
            return "if " .. stateVar .. ">=" .. (mid + 1) .. " then " .. build(mid + 1, hi) .. " else " .. build(lo, mid) .. " end"
        end
    end
    local out
    if mode == "outer" then
        out = "while true do if " .. stateVar .. "<=" .. count .. " then " .. build(0, count - 1) .. " end " .. stateVar .. "=" .. stateVar .. "+1 end"
    else
        local init
        if poolInit then
            init = stateVar .. "=0 "
        else
            init = "local " .. stateVar .. "=0 "
        end
        out = init .. "while true do " .. build(0, count - 1) .. " end"
    end
    return out
end

local function buildDispatchTree(handlers, opVar)
    table.sort(handlers, function(a, b) return a.op < b.op end)
    local function build(list)
        if #list == 1 then
            return list[1].code
        elseif #list == 2 then
            local v = math.random(1, 4)
            if v == 1 then
                return "if " .. opVar .. "<=" .. list[1].op .. " then " .. list[1].code .. " else " .. list[2].code .. " end"
            elseif v == 2 then
                return "if " .. opVar .. ">" .. list[1].op .. " then " .. list[2].code .. " else " .. list[1].code .. " end"
            elseif v == 3 then
                return "if " .. opVar .. "~=" .. list[1].op .. " then " .. list[2].code .. " else " .. list[1].code .. " end"
            else
                return "if " .. opVar .. "==" .. list[1].op .. " then " .. list[1].code .. " else " .. list[2].code .. " end"
            end
        else
            local mid = math.floor(#list / 2)
            if math.random(0, 2) == 0 then mid = math.max(1, math.floor(#list / 3)) end
            local left, right = {}, {}
            for i = 1, mid do left[#left + 1] = list[i] end
            for i = mid + 1, #list do right[#right + 1] = list[i] end
            local v = math.random(1, 4)
            if v == 1 then
                return "if " .. opVar .. "<=" .. list[mid].op .. " then " .. build(left) .. " else " .. build(right) .. " end"
            elseif v == 2 then
                return "if " .. opVar .. ">" .. list[mid].op .. " then " .. build(right) .. " else " .. build(left) .. " end"
            elseif v == 3 then
                return "if " .. opVar .. "<" .. list[mid + 1].op .. " then " .. build(left) .. " else " .. build(right) .. " end"
            else
                return "if " .. opVar .. ">=" .. list[mid + 1].op .. " then " .. build(right) .. " else " .. build(left) .. " end"
            end
        end
    end
    return build(handlers)
end

local KEYWORDS = {
    ["and"] = true, ["break"] = true, ["continue"] = true, ["do"] = true,
    ["else"] = true, ["elseif"] = true, ["end"] = true, ["export"] = true,
    ["false"] = true, ["for"] = true, ["function"] = true, ["if"] = true,
    ["in"] = true, ["local"] = true, ["nil"] = true, ["not"] = true,
    ["or"] = true, ["repeat"] = true, ["return"] = true, ["then"] = true,
    ["true"] = true, ["until"] = true, ["while"] = true,
}

local ANTI_TAMPER_SOURCE = [[
do
    local G = _G

    if type(G) ~= "table" or G._G ~= G then
        while true do end
    end

    if getfenv then
        local env = getfenv(1)
        if type(env) == "table" and env ~= G then
            while true do end
        end
    end

    local pcall         = G.pcall
    local xpcall        = G.xpcall
    local type          = G.type
    local error         = G.error
    local tostring      = G.tostring
    local tonumber      = G.tonumber
    local next          = G.next
    local pairs         = G.pairs
    local ipairs        = G.ipairs
    local select        = G.select
    local rawget        = G.rawget
    local rawset        = G.rawset
    local rawequal      = G.rawequal
    local getmetatable  = G.getmetatable
    local setmetatable  = G.setmetatable
    local unpack        = G.unpack
    local loadstring    = G.loadstring
    local getfenv       = G.getfenv
    local setfenv       = G.setfenv
    local S             = G.string
    local T             = G.table
    local M             = G.math
    local C             = G.coroutine
    local D             = G.debug

    if type(pcall) ~= "function"
        or type(type) ~= "function"
        or type(S) ~= "table"
        or type(T) ~= "table"
        or type(M) ~= "table"
        or type(unpack) ~= "function"
    then
        while true do end
    end

    local failed = false
    local function probe(fn)
        local ok, result = pcall(fn)
        if not ok or result == false then
            failed = true
        end
    end

    local probes = {}

    probes[#probes + 1] = function()
        if type(G) ~= "table" then return false end
        if type(S) ~= "table" then return false end
        if type(T) ~= "table" then return false end
        if type(M) ~= "table" then return false end
        if G._G ~= G then return false end
        if G.string ~= S then return false end
        if G.table ~= T then return false end
        if G.math ~= M then return false end
        return true
    end

    probes[#probes + 1] = function()
        if S.sub("hello", 2, 4) ~= "ell" then return false end
        if S.sub("abcdef", 2, -2) ~= "bcde" then return false end
        if S.byte("A") ~= 65 then return false end
        if S.char(65) ~= "A" then return false end
        if S.len("hello") ~= 5 then return false end
        if S.find("abc123", "123", 1, true) ~= 4 then return false end
        if S.byte("A\0z", 2) ~= 0 then return false end
        if S.char(65, 0, 122) ~= "A\0z" then return false end
        return true
    end

    probes[#probes + 1] = function()
        local t = { 1, 2, 3 }
        T.insert(t, 4)
        if #t ~= 4 or t[4] ~= 4 then return false end
        T.insert(t, 2, 9)
        if T.concat(t, ",") ~= "1,9,2,3,4" then return false end
        if T.remove(t) ~= 4 then return false end
        if T.remove(t, 1) ~= 1 then return false end
        if T.concat({"a","b","c"}, ",") ~= "a,b,c" then return false end
        return true
    end

    probes[#probes + 1] = function()
        if M.floor(3.7) ~= 3 then return false end
        if M.floor(-1.25) ~= -2 then return false end
        if M.ceil(3.1) ~= 4 then return false end
        if M.abs(-17) ~= 17 then return false end
        local nan = 0 / 0
        if nan == nan then return false end
        if (-17 % 5) ~= 3 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local ok, err = pcall(function() error("x", 0) end)
        if ok then return false end
        if type(err) ~= "string" then return false end
        if S.find(err, "x", 1, true) == nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        local handled = false
        local ok, r = xpcall(
            function() error("boom", 0) end,
            function(msg) handled = true; return "h:" .. tostring(msg) end
        )
        if ok then return false end
        if not handled then return false end
        if type(r) ~= "string" or S.sub(r, 1, 2) ~= "h:" then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(D) ~= "table" then return true end
        if type(D.getinfo) ~= "function" then return true end
        local function isC(fn)
            local ok, info = pcall(D.getinfo, fn, "S")
            return ok and type(info) == "table" and info.what == "C"
        end
        if not isC(G.pcall) then return false end
        if not isC(G.tostring) then return false end
        if not isC(G.type) then return false end
        if not isC(S.sub) then return false end
        local f = function() return 1 end
        if isC(f) then return false end
        return true
    end

    probes[#probes + 1] = function()
        if getmetatable(S) ~= nil then return false end
        if getmetatable(T) ~= nil then return false end
        if getmetatable(M) ~= nil then return false end
        if getmetatable(G) ~= nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        local writes = {}
        local mt = {
            __index    = function(_, k) return "i:" .. tostring(k) end,
            __newindex = function(_, k, v) writes[k] = v end,
            __add      = function(l, r) return rawget(l, "v") + rawget(r, "v") end,
            __tostring = function() return "obj" end,
        }
        local a = setmetatable({ v = 13 }, mt)
        local b = setmetatable({ v = 7 }, mt)
        if a.missing ~= "i:missing" then return false end
        a.rec = 41
        if writes.rec ~= 41 then return false end
        if a + b ~= 20 then return false end
        if tostring(a) ~= "obj" then return false end
        if getmetatable(a) ~= mt then return false end
        if not rawequal(a, a) then return false end
        if rawequal(a, b) then return false end
        rawset(a, "r", 53)
        if rawget(a, "r") ~= 53 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if not C then return true end
        local co = C.create(function(v)
            local r = C.yield(v + 1)
            return r + 2
        end)
        if C.status(co) ~= "suspended" then return false end
        local ok1, y = C.resume(co, 9)
        if not ok1 or y ~= 10 then return false end
        if C.status(co) ~= "suspended" then return false end
        local ok2, r = C.resume(co, 11)
        if not ok2 or r ~= 13 then return false end
        if C.status(co) ~= "dead" then return false end
        return true
    end

    probes[#probes + 1] = function()
        local c = 0
        for k, v in pairs({ a = 1, b = 2 }) do
            if not ((k == "a" and v == 1) or (k == "b" and v == 2)) then
                return false
            end
            c = c + 1
        end
        if c ~= 2 then return false end
        c = 0
        for i, v in ipairs({ 3, 5, 7 }) do
            if v ~= i * 2 + 1 then return false end
            c = c + 1
        end
        if c ~= 3 then return false end
        if next({}) ~= nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        local function f(...)
            return select("#", ...), ...
        end
        local c, a, b, d = f("head", nil, "tail")
        if c ~= 3 then return false end
        if a ~= "head" then return false end
        if b ~= nil then return false end
        if d ~= "tail" then return false end
        local u1, u2, u3 = unpack({ 10, 20, 30 })
        if u1 ~= 10 or u2 ~= 20 or u3 ~= 30 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(getfenv) ~= "function" or type(setfenv) ~= "function" then
            return true
        end
        local env = { val = 42 }
        local fn = loadstring("return val")
        if type(fn) ~= "function" then return true end
        setfenv(fn, env)
        if fn() ~= 42 then return false end
        env.val = 100
        if fn() ~= 100 then return false end
        local env2 = { val = 7 }
        setfenv(fn, env2)
        if fn() ~= 7 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(loadstring) ~= "function" then return true end
        local ok, fn, err = pcall(loadstring, "local =")
        if not ok then return false end
        if fn ~= nil then return false end
        if type(err) ~= "string" then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(loadstring) ~= "function" then return true end
        local fn = loadstring("return 19, nil, 23")
        if type(fn) ~= "function" then return false end
        local a, b, c = fn()
        if a ~= 19 or b ~= nil or c ~= 23 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if G.pcall ~= pcall then return false end
        if G.xpcall ~= xpcall then return false end
        if G.type ~= type then return false end
        if G.error ~= error then return false end
        if G.tostring ~= tostring then return false end
        if G.tonumber ~= tonumber then return false end
        if G.next ~= next then return false end
        if G.pairs ~= pairs then return false end
        if G.ipairs ~= ipairs then return false end
        if G.select ~= select then return false end
        if G.rawget ~= rawget then return false end
        if G.rawset ~= rawset then return false end
        if G.rawequal ~= rawequal then return false end
        if G.getmetatable ~= getmetatable then return false end
        if G.setmetatable ~= setmetatable then return false end
        if G.unpack ~= unpack then return false end
        if G.loadstring ~= loadstring then return false end
        if G.getfenv ~= getfenv then return false end
        if G.setfenv ~= setfenv then return false end
        if G.string ~= S then return false end
        if G.table ~= T then return false end
        if G.math ~= M then return false end
        if G.coroutine ~= C then return false end
        return true
    end

    probes[#probes + 1] = function()
        local depth = 0
        local function dive()
            depth = depth + 1
            if depth > 200 then return end
            pcall(dive)
        end
        dive()
        if depth < 20 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if getfenv then
            local env = getfenv(1)
            if type(env) == "table" and env ~= G then
                return false
            end
        end
        if G.print == nil then return false end
        if G.type == nil then return false end
        if G.string == nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        if S.format("%02x:%s", 15, "ok") ~= "0f:ok" then return false end
        if S.format("%d", 42) ~= "42" then return false end
        if S.format("%s", nil) ~= "nil" then return false end
        if S.rep("xy", 3) ~= "xyxyxy" then return false end
        if S.rep("x", 0) ~= "" then return false end
        if S.reverse("abc") ~= "cba" then return false end
        if S.reverse("abc\0") ~= "\0cba" then return false end
        if S.lower("ABC") ~= "abc" then return false end
        if S.upper("abc") ~= "ABC" then return false end
        if S.match("hello123", "%d+") ~= "123" then return false end
        local a, b = S.match("key=value", "(%w+)=(%w+)")
        if a ~= "key" or b ~= "value" then return false end
        return true
    end

    probes[#probes + 1] = function()
        local r1, c1 = S.gsub("hello world", "o", "0")
        if r1 ~= "hell0 w0rld" or c1 ~= 2 then return false end
        local r2 = S.gsub("abc", "(%w)", function(x) return S.upper(x) end)
        if r2 ~= "ABC" then return false end
        local map = { a = "A", b = "B", c = "C" }
        local r3 = S.gsub("abc", "%w", map)
        if r3 ~= "ABC" then return false end
        local r4, c4 = S.gsub("aaa", "a", "b", 2)
        if r4 ~= "bba" or c4 ~= 2 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local out = {}
        for word in S.gmatch("one two three", "%a+") do
            out[#out + 1] = word
        end
        if #out ~= 3 then return false end
        if out[1] ~= "one" or out[2] ~= "two" or out[3] ~= "three" then
            return false
        end
        return true
    end

    probes[#probes + 1] = function()
        if tonumber("ff", 16) ~= 255 then return false end
        if tonumber("FF", 16) ~= 255 then return false end
        if tonumber("0x10") ~= 16 then return false end
        if tonumber("10", 2) ~= 2 then return false end
        if tonumber("3.14") ~= 3.14 then return false end
        if tonumber("1e2") ~= 100 then return false end
        if tonumber(" 42 ") ~= 42 then return false end
        if tonumber("") ~= nil then return false end
        if tonumber("abc") ~= nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        if M.fmod(7, 3) ~= 1 then return false end
        if M.fmod(-7, 3) ~= -1 then return false end
        if M.fmod(7, -3) ~= 1 then return false end
        local i, f = M.modf(3.7)
        if i ~= 3 or M.abs(f - 0.7) > 1e-9 then return false end
        local i2, f2 = M.modf(-3.7)
        if i2 ~= -3 or M.abs(f2 + 0.7) > 1e-9 then return false end
        if type(M.random) ~= "function" then return false end
        if type(M.randomseed) ~= "function" then return false end
        M.randomseed(12345)
        local r1 = M.random(1, 1000000)
        M.randomseed(12345)
        local r2 = M.random(1, 1000000)
        if r1 ~= r2 then return false end
        for _ = 1, 10 do
            local v = M.random(1, 100)
            if v < 1 or v > 100 or v ~= M.floor(v) then return false end
        end
        return true
    end

    probes[#probes + 1] = function()
        local t = { 3, 1, 4, 1, 5, 9, 2, 6 }
        T.sort(t)
        for i = 2, #t do
            if t[i] < t[i - 1] then return false end
        end
        local t2 = { 3, 1, 4, 1, 5 }
        T.sort(t2, function(a, b) return a > b end)
        for i = 2, #t2 do
            if t2[i] > t2[i - 1] then return false end
        end
        return true
    end

    probes[#probes + 1] = function()
        if not S.dump or not loadstring then return true end
        local chunk = loadstring("local x = 41; return function() return x + 1 end")
        if type(chunk) ~= "function" then return true end
        local f = chunk()
        if type(f) ~= "function" then return false end
        if f() ~= 42 then return false end
        local dumped = S.dump(f)
        if type(dumped) ~= "string" or #dumped == 0 then return false end
        local g = loadstring(dumped)
        if type(g) ~= "function" then return false end
        if g() ~= 42 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local closures = {}
        for i = 1, 3 do
            local captured = i
            closures[i] = function(inc)
                captured = captured + inc
                return captured
            end
        end
        if closures[1](4) ~= 5 then return false end
        if closures[1](2) ~= 7 then return false end
        if closures[2](3) ~= 5 then return false end
        if closures[3](1) ~= 4 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local function multi() return 17, nil, 29 end
        if select("#", multi()) ~= 3 then return false end
        local a, b, c = multi()
        if a ~= 17 then return false end
        if b ~= nil then return false end
        if c ~= 29 then return false end
        local function takes(...) return select("#", ...) end
        if takes(multi(), "extra") ~= 2 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local ok, err = pcall(function() error("plain") end)
        if ok then return false end
        if type(err) ~= "string" then return false end
        if S.find(err, "plain", 1, true) == nil then return false end
        local ok2, err2 = pcall(function() error("only", 0) end)
        if ok2 then return false end
        if err2 ~= "only" then return false end
        return true
    end

    probes[#probes + 1] = function()
        local ok, err = pcall(function() assert(false, "custom msg") end)
        if ok then return false end
        if type(err) ~= "string" then return false end
        if S.find(err, "custom msg", 1, true) == nil then return false end
        local ok2, err2 = pcall(function() assert(false) end)
        if ok2 then return false end
        if type(err2) ~= "string" then return false end
        if S.find(err2, "assertion failed", 1, true) == nil then return false end
        local ok3, ret = pcall(function() return assert(42) end)
        if not ok3 then return false end
        if ret ~= 42 then return false end
        return true
    end

    probes[#probes + 1] = function()
        local protected = setmetatable({}, { __metatable = "locked" })
        if getmetatable(protected) ~= "locked" then return false end
        local ok = pcall(setmetatable, protected, {})
        if ok then return false end
        return true
    end

    probes[#probes + 1] = function()
        if not C then return true end
        if type(C.wrap) ~= "function" then return false end
        if type(C.running) ~= "function" then return false end
        local wrapped = C.wrap(function(a)
            local b = C.yield(a + 1)
            return b * 2
        end)
        if wrapped(10) ~= 11 then return false end
        if wrapped(5) ~= 10 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(D) ~= "table" then return true end
        if type(D.traceback) ~= "function" then return true end
        local tb = D.traceback("marker")
        if type(tb) ~= "string" then return false end
        if S.find(tb, "marker", 1, true) == nil then return false end
        if S.find(tb, "stack traceback", 1, true) == nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(loadstring) ~= "function" then return true end
        local fn = loadstring("return 1", "=mychunk")
        if type(fn) ~= "function" then return false end
        if fn() ~= 1 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if type(G.collectgarbage) ~= "function" then return true end
        local wt = setmetatable({}, { __mode = "v" })
        local mt = getmetatable(wt)
        if type(mt) ~= "table" or mt.__mode ~= "v" then return false end
        if G.collectgarbage("count") == nil then return false end
        return true
    end

    probes[#probes + 1] = function()
        if _ENV ~= nil then return false end
        if type(getfenv) == "function" then
            if getfenv(0) ~= G then return false end
        end
        return true
    end

    probes[#probes + 1] = function()
        local b1, b2, b3 = S.byte("ABC", 1, 3)
        if b1 ~= 65 or b2 ~= 66 or b3 ~= 67 then return false end
        if S.char(65, 66, 67) ~= "ABC" then return false end
        if S.byte(S.char(255)) ~= 255 then return false end
        return true
    end

    probes[#probes + 1] = function()
        if G.pcall ~= pcall then return false end
        if G.xpcall ~= xpcall then return false end
        if G.type ~= type then return false end
        if G.error ~= error then return false end
        if G.tostring ~= tostring then return false end
        if G.tonumber ~= tonumber then return false end
        if G.select ~= select then return false end
        if G.rawget ~= rawget then return false end
        if G.rawset ~= rawset then return false end
        if G.rawequal ~= rawequal then return false end
        if G.getmetatable ~= getmetatable then return false end
        if G.setmetatable ~= setmetatable then return false end
        if G.string ~= S then return false end
        if G.table ~= T then return false end
        if G.math ~= M then return false end
        if G.coroutine ~= C then return false end
        if G.debug ~= D then return false end
        return true
    end

    local seed = 0
    if G.os and type(G.os.time) == "function" then
        local ok, t = pcall(G.os.time)
        if ok and type(t) == "number" then seed = t end
    end
    local order = {}
    for i = 1, #probes do order[i] = i end
    for i = #order, 2, -1 do
        seed = (seed * 1103515245 + 12345) % 2147483648
        local j = (seed % i) + 1
        order[i], order[j] = order[j], order[i]
    end

    for i = 1, #order do
        probe(probes[order[i]])
        if failed then break end
    end

    if failed then
        local kind = (seed % 4) + 1
        if kind == 1 then
            while true do end
        elseif kind == 2 then
            local mt = {
                __index    = function() while true do end end,
                __newindex = function() while true do end end,
                __tostring = function() while true do end end,
            }
            local t = setmetatable({}, mt)
            local _ = t.anything
        elseif kind == 3 then
            local function hang() while true do end end
            while true do hang() end
        else
            if C then
                local co = C.create(function() while true do end end)
                C.resume(co)
            end
            while true do end
        end
    end
end
]]

function VMGen.Obfuscate(sourceCode)
    if #sourceCode == 0 then return "", 0, 0 end

    local usedOps = {}
    local function newOp()
        while true do
            local op = math.random(10, 250)
            if not usedOps[op] then
                usedOps[op] = true
                return op
            end
        end
    end

    local ISA = {
        OP_LOADK     = newOp(), OP_LOADBOOL  = newOp(), OP_LOADNIL   = newOp(), OP_MOVE      = newOp(),
        OP_GETGLOBAL = newOp(), OP_SETGLOBAL = newOp(), OP_GETUPVAL  = newOp(), OP_SETUPVAL  = newOp(),
        OP_NEWTABLE  = newOp(), OP_GETTABLE  = newOp(), OP_SETTABLE  = newOp(), OP_ADD       = newOp(),
        OP_SUB       = newOp(), OP_MUL       = newOp(), OP_DIV       = newOp(), OP_IDIV      = newOp(),
        OP_MOD       = newOp(), OP_POW       = newOp(), OP_CONCAT    = newOp(), OP_NOT       = newOp(),
        OP_UNM       = newOp(), OP_LEN       = newOp(), OP_EQ        = newOp(), OP_LT        = newOp(),
        OP_LE        = newOp(), OP_JUMP      = newOp(), OP_JUMPIFNOT = newOp(), OP_JUMPIF    = newOp(),
        OP_CLOSURE   = newOp(), OP_CALL      = newOp(), OP_RETURN    = newOp(), OP_CLOSE     = newOp(),
        OP_HALT      = newOp(),
        OP_PREP_ENV        = newOp(), OP_PREP_TOP       = newOp(), OP_PREP_LUPVALS   = newOp(),
        OP_PREP_VARARG     = newOp(), OP_PREP_PCOUNT    = newOp(), OP_PREP_STACK     = newOp(),
        OP_PREP_ARGS       = newOp(), OP_PREP_CONSTS    = newOp(), OP_PREP_PROTOS    = newOp(),
        OP_PREP_PARAMS     = newOp(), OP_PREP_STACKARGS = newOp(), OP_PREP_VARARGSIZE = newOp(),
        OP_CALL_GENERAL    = newOp(), OP_CALL_B2       = newOp(), OP_CALL_B1        = newOp(),
        OP_CALL_C1         = newOp(), OP_CALL_B2C1     = newOp(), OP_CALL_B1C1      = newOp(),
        OP_CALL_C2         = newOp(), OP_CALL_B2C2     = newOp(), OP_CALL_B1C2      = newOp(),
        OP_RETURN_GENERAL  = newOp(), OP_RETURN_B2     = newOp(), OP_RETURN_B3      = newOp(),
        OP_RETURN_B1       = newOp(),
    }

    local fullSource = ANTI_TAMPER_SOURCE .. "\n" .. sourceCode

    local tokens = Lexer.Tokenize(fullSource)
    local ast = Parser.Parse(tokens)
    ast = AstOptimizer.OptimizeBlock(ast)
    ast = ControlStructure.Rewrite(ast)
    ast = CFRewriter.Rewrite(ast)
    ast = GenericFlattener.Rewrite(ast)

    local rootProto = BytecodeCompiler.Compile(ast, ISA)
    BytecodeOptimizer.Optimize(rootProto, ISA)

    local rawBytecode = ProtoSerializer.Serialize(rootProto)

    local xorKey = math.random(1, 255)
    local xored = {}
    for i = 1, #rawBytecode do
        local b = string.byte(rawBytecode, i)
        local a, c, p = b, xorKey, 1
        local result = 0
        while a > 0 and c > 0 do
            local ra, rc = a % 2, c % 2
            if ra ~= rc then result = result + p end
            a, c, p = (a - ra) / 2, (c - rc) / 2, p * 2
        end
        if a < c then a = c end
        while a > 0 do
            local ra = a % 2
            if ra > 0 then result = result + p end
            a, p = (a - ra) / 2, p * 2
        end
        xored[i] = string.char(result)
    end

    local payload = lzwCompressUppercase(table.concat(xored))

    local k3 = math.random(10000, 990000)
    local k4 = math.random(10000, 990000)
    local k5 = math.random(10000, 990000)
    local sum = xorKey + k3 + k4 + k5
    local k2b = math.random(10000, 900000)
    local k1b = 0
    do
        local a, b, p = sum, k2b, 1
        local res = 0
        while a > 0 or b > 0 do
            local ra, rb = a % 2, b % 2
            if ra ~= rb then res = res + p end
            a, b, p = (a - ra) / 2, (b - rb) / 2, p * 2
        end
        k1b = res
    end

    local keyExpr = "bi(" .. k1b .. "," .. k2b .. ")-" .. k3 .. "-" .. k4 .. "-" .. k5

    local idCounter = 27
    local function nextShortIdent()
        while true do
            local n = idCounter
            idCounter = idCounter + 1
            local c2 = (n % 26) + 1
            local c1 = math.floor(n / 26) + 1
            local name = string.char(96 + c1, 96 + c2)
            if not KEYWORDS[name] and name ~= "ba" then
                return name
            end
        end
    end

    nextShortIdent()
    local v_state    = "b"
    local v_bc       = nextShortIdent()
    local v_bd       = nextShortIdent()
    local v_be       = nextShortIdent()
    local v_bf       = nextShortIdent()
    local v_bg       = nextShortIdent()
    local v_bh       = nextShortIdent()
    nextShortIdent()
    local v_bi       = "cr"
    local v_bj       = nextShortIdent()
    local v_r_state  = nextShortIdent()
    local v_bl       = nextShortIdent()
    local v_bm       = nextShortIdent()
    local v_bd_st    = nextShortIdent()
    local v_bn       = nextShortIdent()
    local v_h_state  = nextShortIdent()
    local v_ca       = nextShortIdent()
    local v_cb       = nextShortIdent()
    local v_cc       = nextShortIdent()
    local v_u8       = nextShortIdent()
    local v_u16      = nextShortIdent()
    local v_readP    = nextShortIdent()
    local v_rp_st    = nextShortIdent()
    local v_pr       = nextShortIdent()
    local v_unbox    = nextShortIdent()
    local v_setreg   = nextShortIdent()
    local v_ins      = nextShortIdent()
    local v_op       = nextShortIdent()
    local v_t1       = nextShortIdent()
    local v_t2       = nextShortIdent()
    local v_t3       = nextShortIdent()
    local v_key      = nextShortIdent()

    local v_env      = nextShortIdent()
    local v_top      = nextShortIdent()
    local v_lupvals  = nextShortIdent()
    local v_vararg   = nextShortIdent()
    local v_pcount   = nextShortIdent()
    local v_stk      = nextShortIdent()
    local v_args     = nextShortIdent()
    local v_const    = nextShortIdent()
    local v_proto    = nextShortIdent()
    local v_params   = nextShortIdent()

    local bd_blocks = {
        "if " .. v_bg .. ">#" .. v_bc .. " then return nil end " .. v_bl .. "=v(g(" .. v_bc .. "," .. v_bg .. "," .. v_bg .. "),36)if not " .. v_bl .. " then return nil end",
        v_bg .. "=" .. v_bg .. "+1",
        v_bm .. "=v(g(" .. v_bc .. "," .. v_bg .. "," .. v_bg .. "+" .. v_bl .. "-1),36)",
        v_bg .. "=" .. v_bg .. "+" .. v_bl
    }
    local bd_cff = generateCFF(bd_blocks, v_bd_st, nil, true)

    local r_blocks = {
        v_bf .. "," .. v_bj .. "," .. v_be .. "='','',{} " .. v_bi .. "={} " .. v_bh .. "=256 for i=0," .. v_bh .. "-1 do " .. v_bi .. "[i]=f(i)end",
        v_bg .. "=1 " .. v_bd .. "=function()local " .. v_bl .. "," .. v_bm .. " " .. bd_cff .. " return " .. v_bm .. " end",
        v_bf .. "=f(" .. v_bd .. "())" .. v_be .. "[1]=" .. v_bf,
        "while " .. v_bg .. "<=#" .. v_bc .. " do local " .. v_bn .. "=" .. v_bd .. "()if not " .. v_bn .. " then break end if " .. v_bi .. "[" .. v_bn .. "]then " .. v_bj .. "=" .. v_bi .. "[" .. v_bn .. "]else " .. v_bj .. "=" .. v_bf .. "..g(" .. v_bf .. ",1,1)end;" .. v_be .. "[#" .. v_be .. "+1]=" .. v_bj .. ";" .. v_bi .. "[" .. v_bh .. "]=" .. v_bf .. "..g(" .. v_bj .. ",1,1);" .. v_bh .. "=" .. v_bh .. "+1;" .. v_bf .. "=" .. v_bj .. " end"
    }
    local r_cff = generateCFF(r_blocks, v_r_state)

    local h_blocks = {
        "r,v=1,0",
        "while a>0 and j>0 do local " .. v_bc .. "," .. v_bd .. "=a%2,j%2 if " .. v_bc .. "~=" .. v_bd .. " then v=v+r end a,j,r=(a-" .. v_bc .. ")/2,(j-" .. v_bd .. ")/2,r*2 end",
        "if a<j then a=j end while a>0 do local " .. v_bc .. "=a%2 if " .. v_bc .. ">0 then v=v+r end a,r=(a-" .. v_bc .. ")/2,r*2 end"
    }
    local h_cff = generateCFF(h_blocks, v_h_state)

    local _kused = {}
    local function _kreg() local n repeat n = math.random(1, 256) until not _kused[n]; _kused[n] = true return n end
    local K_OP, K_A, K_B, K_C = _kreg(), _kreg(), _kreg(), _kreg()
    local K_H1, K_H2, K_UP, K_CONST, K_INSTR, K_PROTO = _kreg(), _kreg(), _kreg(), _kreg(), _kreg(), _kreg()
    local rp_blocks = {
        v_pr .. "={[" .. K_H1 .. "]=" .. v_u8 .. "(),[" .. K_H2 .. "]=" .. v_u8 .. "(),[" .. K_UP .. "]={},[" .. K_CONST .. "]={},[" .. K_INSTR .. "]={},[" .. K_PROTO .. "]={}}",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[" .. K_UP .. "][i]={" .. v_u8 .. "()," .. v_u16 .. "()}end",
        "for i=1," .. v_u16 .. "()do local " .. v_t1 .. "=" .. v_u8 .. "()if " .. v_t1 .. "==1 then local " .. v_t2 .. "=" .. v_u16 .. "()" .. v_pr .. "[" .. K_CONST .. "][i]=v(g(" .. v_cc .. ",p,p+" .. v_t2 .. "-1))p=p+" .. v_t2 .. " elseif " .. v_t1 .. "==2 then local " .. v_t2 .. "=" .. v_u16 .. "()" .. v_pr .. "[" .. K_CONST .. "][i]=g(" .. v_cc .. ",p,p+" .. v_t2 .. "-1)p=p+" .. v_t2 .. " elseif " .. v_t1 .. "==3 then " .. v_pr .. "[" .. K_CONST .. "][i]=(" .. v_u8 .. "()==1)else " .. v_pr .. "[" .. K_CONST .. "][i]=nil end end",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[" .. K_INSTR .. "][i]={[" .. K_OP .. "]=" .. v_u8 .. "(),[" .. K_A .. "]=" .. v_u16 .. "(),[" .. K_B .. "]=" .. v_u16 .. "(),[" .. K_C .. "]=" .. v_u16 .. "()}p=p+1 end",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[" .. K_PROTO .. "][i]=" .. v_readP .. "()end"
    }
    local rp_cff = generateCFF(rp_blocks, v_rp_st, nil, true)

    local callCommon = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])local " .. v_t2 .. "=" .. v_ins .. "[" .. K_B .. "]local " .. v_t3 .. "=" .. v_ins .. "[" .. K_C .. "]"
    local callVM = "if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_t3 .. "," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "}local " .. v_bc .. "={}for i=1," .. v_t2 .. " do " .. v_bc .. "[i]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]+i])end;s=" .. v_t1 .. "[2]t=1;" .. v_args .. "=" .. v_bc .. ";e=" .. v_t1 .. "[3]"
    local callC = "else local " .. v_bc .. "={}for i=1," .. v_t2 .. " do " .. v_bc .. "[i]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]+i])end;local " .. v_bd .. "={" .. v_t1 .. "(z(" .. v_bc .. ",1," .. v_t2 .. "))}for i=1," .. v_t3 .. " do " .. v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]+i-1," .. v_bd .. "[i])end end;"

    local retCommon = "local " .. v_t1 .. "={}for i=1," .. v_ins .. "[" .. K_B .. "]do " .. v_t1 .. "[i]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]+i-1])end;"
    local retReturn = "if #o==0 then do return z(" .. v_t1 .. ",1," .. v_ins .. "[" .. K_B .. "])end else local " .. v_t2 .. "=o[#o]o[#o]=nil;s=" .. v_t2 .. "[1]t=" .. v_t2 .. "[2]" .. v_stk .. "=" .. v_t2 .. "[3]e=" .. v_t2 .. "[4]" .. v_env .. "=" .. v_t2 .. "[7]" .. v_top .. "=" .. v_t2 .. "[8]" .. v_lupvals .. "=" .. v_t2 .. "[9]" .. v_vararg .. "=" .. v_t2 .. "[10]" .. v_pcount .. "=" .. v_t2 .. "[11]" .. v_args .. "=" .. v_t2 .. "[12]" .. v_const .. "=" .. v_t2 .. "[13]" .. v_proto .. "=" .. v_t2 .. "[14]" .. v_params .. "=" .. v_t2 .. "[15]for i=1," .. v_t2 .. "[6]do " .. v_setreg .. "(" .. v_t2 .. "[5]+i-1," .. v_t1 .. "[i])end end;"

    local handlers = {
        { op = ISA.OP_PREP_ENV,        code = v_env .. "=w;" },
        { op = ISA.OP_PREP_TOP,        code = v_top .. "=-1;" },
        { op = ISA.OP_PREP_LUPVALS,    code = v_lupvals .. "={};" },
        { op = ISA.OP_PREP_VARARG,     code = v_vararg .. "={};" },
        { op = ISA.OP_PREP_PCOUNT,     code = v_pcount .. "=0;" },
        { op = ISA.OP_PREP_STACK,      code = v_stk .. "={};" },
        { op = ISA.OP_PREP_ARGS,       code = v_args .. "=" .. v_args .. " or{};" },
        { op = ISA.OP_PREP_CONSTS,     code = v_const .. "=s[" .. K_CONST .. "];" },
        { op = ISA.OP_PREP_PROTOS,     code = v_proto .. "=s[" .. K_PROTO .. "];" },
        { op = ISA.OP_PREP_PARAMS,     code = v_params .. "=" .. v_ins .. "[" .. K_A .. "];" },
        { op = ISA.OP_PREP_STACKARGS,  code = "for i=1," .. v_params .. " do " .. v_stk .. "[i-1]=" .. v_args .. "[i] end;" },
        { op = ISA.OP_PREP_VARARGSIZE, code = "for i=" .. v_params .. "+1,#" .. v_args .. " do " .. v_vararg .. "[#" .. v_vararg .. "+1]=" .. v_args .. "[i] end;" },

        { op = ISA.OP_LOADK,     code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_const .. "[" .. v_ins .. "[" .. K_B .. "]]);" },
        { op = ISA.OP_LOADBOOL,  code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]~=0);" },
        { op = ISA.OP_LOADNIL,   code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],nil);" },
        { op = ISA.OP_MOVE,      code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]));" },
        { op = ISA.OP_GETGLOBAL, code = "local " .. v_t1 .. "=" .. v_const .. "[" .. v_ins .. "[" .. K_B .. "]];" .. v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_env .. "[" .. v_t1 .. "]~=nil and " .. v_env .. "[" .. v_t1 .. "]or _G[" .. v_t1 .. "]);" },
        { op = ISA.OP_SETGLOBAL, code = v_env .. "[" .. v_const .. "[" .. v_ins .. "[" .. K_B .. "]]]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]);" },
        { op = ISA.OP_GETUPVAL,  code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],e[" .. v_ins .. "[" .. K_B .. "]][2]);" },
        { op = ISA.OP_SETUPVAL,  code = "e[" .. v_ins .. "[" .. K_A .. "]][2]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]);" },
        { op = ISA.OP_NEWTABLE,  code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],{});" },
        { op = ISA.OP_GETTABLE,  code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])[" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]])]);" },
        { op = ISA.OP_SETTABLE,  code = v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])[" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])]=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]);" },
        { op = ISA.OP_ADD,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_SUB,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_MUL,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_DIV,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])/" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_IDIV,      code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],d(" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])/" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]])));" },
        { op = ISA.OP_MOD,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])%" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_POW,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])^" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_CONCAT,    code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],c(" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]))..c(" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]])));" },
        { op = ISA.OP_NOT,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]));" },
        { op = ISA.OP_UNM,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]));" },
        { op = ISA.OP_LEN,       code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],#" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]]));" },
        { op = ISA.OP_EQ,        code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])==" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_LT,        code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])<" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_LE,        code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])<=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = ISA.OP_JUMP,      code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = ISA.OP_JUMPIFNOT, code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = ISA.OP_JUMPIF,    code = "if " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = ISA.OP_CLOSE,     code = "local " .. v_t1 .. "=" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==l then " .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]=" .. v_t1 .. "[2]end;" },
        {
            op = ISA.OP_CLOSURE,
            code = "local " .. v_t1 .. "=" .. v_proto .. "[" .. v_ins .. "[" .. K_B .. "]]local " .. v_t2 .. "={}for i=1,#" .. v_t1 .. "[" .. K_UP .. "]do local " .. v_t3 .. "=" .. v_t1 .. "[" .. K_UP .. "][i]if " .. v_t3 .. "[1]==1 then local " .. v_bc .. "=" .. v_stk .. "[" .. v_t3 .. "[2]]if cq(" .. v_bc .. ")~='table'or " .. v_bc .. "[1]~=l then " .. v_bc .. "={l," .. v_bc .. "}" .. v_stk .. "[" .. v_t3 .. "[2]]=" .. v_bc .. " end;" .. v_t2 .. "[i]=" .. v_bc .. " else " .. v_t2 .. "[i]=e[" .. v_t3 .. "[2]]end end;" .. v_setreg .. "(" .. v_ins .. "[" .. K_A .. "],{k," .. v_t1 .. "," .. v_t2 .. "});"
        },
        { op = ISA.OP_CALL_GENERAL, code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B2,      code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B1,      code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_C1,      code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B2C1,    code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B1C1,    code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_C2,      code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B2C2,    code = callCommon .. callVM .. callC },
        { op = ISA.OP_CALL_B1C2,    code = callCommon .. callVM .. callC },
        { op = ISA.OP_RETURN_GENERAL, code = retCommon .. retReturn },
        { op = ISA.OP_RETURN_B2,      code = retCommon .. retReturn },
        { op = ISA.OP_RETURN_B3,      code = retCommon .. retReturn },
        { op = ISA.OP_RETURN_B1,      code = retCommon .. retReturn },
        { op = ISA.OP_HALT,      code = "break;" },
        -- dead handlers: inflate the dispatch tree; the serializer never emits these opcodes
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])+" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])-" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_B .. "]])*" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_C .. "]]));" },
        { op = newOp(), code = "t=" .. v_ins .. "[" .. K_A .. "];" },
        { op = newOp(), code = "if not " .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = v_setreg .. "(" .. v_ins .. "[" .. K_A .. "]," .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]]));" },
        { op = newOp(), code = "local " .. v_t1 .. "=" .. v_unbox .. "(" .. v_stk .. "[" .. v_ins .. "[" .. K_A .. "]])if cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then t=" .. v_ins .. "[" .. K_B .. "]end;" },
        { op = newOp(), code = "o[#o+1]={s,t," .. v_stk .. ",e," .. v_ins .. "[" .. K_A .. "]," .. v_ins .. "[" .. K_B .. "]," .. v_env .. "," .. v_top .. "," .. v_lupvals .. "," .. v_vararg .. "," .. v_pcount .. "," .. v_args .. "," .. v_const .. "," .. v_proto .. "," .. v_params .. "};" },
    }

    local dispatchTree = buildDispatchTree(handlers, v_op)

    local main_blocks = {
        "c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,bk,bl,bm,bn,bo,bq,br,bs,bt,bu,bv,by,bz,cf,cg,ch,ci,cj,ck,cl,cm,cn,co,cp,cq,cr=nil",
        "y,f,g,q,j,w,m,n,z,v,u,cq,c,d=string.byte,string.char,string.sub,table.concat,math.ldexp,(getfenv and getfenv())or _ENV or _G,setmetatable,select,unpack or table.unpack,tonumber,next,type,tostring,math.floor",
        "bi=function(a,j)local r,v " .. h_cff .. " return v end",
        "t=function(" .. v_bc .. ")local " .. v_bf .. "," .. v_bj .. "," .. v_be .. "='','',{} " .. v_bi .. "={} " .. v_bh .. "=256 for i=0," .. v_bh .. "-1 do " .. v_bi .. "[i]=f(i)end " .. v_bg .. "=1 " .. v_bd .. "=function()local " .. v_bl .. "," .. v_bm .. " " .. bd_cff .. " return " .. v_bm .. " end " .. v_bf .. "=f(" .. v_bd .. "()) " .. v_be .. "[1]=" .. v_bf .. " while " .. v_bg .. "<=#" .. v_bc .. " do local " .. v_bn .. "=" .. v_bd .. "() if not " .. v_bn .. " then break end if " .. v_bi .. "[" .. v_bn .. "] then " .. v_bj .. "=" .. v_bi .. "[" .. v_bn .. "] else " .. v_bj .. "=" .. v_bf .. "..g(" .. v_bf .. ",1,1) end;" .. v_be .. "[#" .. v_be .. "+1]=" .. v_bj .. ";" .. v_bi .. "[" .. v_bh .. "]=" .. v_bf .. "..g(" .. v_bj .. ",1,1);" .. v_bh .. "=" .. v_bh .. "+1;" .. v_bf .. "=" .. v_bj .. " end return q(" .. v_be .. ") end",
        generateCFF({
            v_key .. "=" .. keyExpr .. ";ba=t(a)",
            v_ca .. "=" .. v_key .. ";" .. v_cb .. "={}for i=1,#ba do " .. v_cb .. "[i]=f(bi(y(ba,i,i)," .. v_ca .. "))end;" .. v_cc .. "=q(" .. v_cb .. ");p=1;k={};l={};e=nil",
            "bo=function(a,j)local r if a==0 then return 0,0 end local l=1 while a>=2 do a=a/2 l=l+1 end while true do if a<1 then break end a=a/2 end return a,l end",
            "f=function(...)return{...},n('#',...)end",
            "bh=function(a,j)return w(a-j)end"
        }, "bb", nil, math.random(0, 1) == 0, true),
        generateCFF({
            v_u8 .. "=function()local " .. v_t1 .. "=y(" .. v_cc .. ",p)or 0;p=p+1 return " .. v_t1 .. " end",
            v_u16 .. "=function()local " .. v_t1 .. "," .. v_t2 .. "=y(" .. v_cc .. ",p)or 0,y(" .. v_cc .. ",p+1)or 0;p=p+2 return " .. v_t1 .. "*256+" .. v_t2 .. " end",
            v_readP .. "=function()local " .. v_pr .. " " .. rp_cff .. " return " .. v_pr .. " end;bd,bh=nil"
        }, "bk", nil, math.random(0, 1) == 0, true)
    }

    local main_cff = generateCFF(main_blocks, v_state, "outer")
    local factory = "local a={};local function a(b,e)local s=b;local o={};local t=1;local "
        .. v_unbox .. "=function(" .. v_t1 .. ")return(cq(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==l)and " .. v_t1 .. "[2]or " .. v_t1 .. " end;local "
        .. v_setreg .. "=function(" .. v_t1 .. "," .. v_t2 .. ")local " .. v_t3 .. "=" .. v_stk .. "[" .. v_t1 .. "]if cq(" .. v_t3 .. ")=='table'and " .. v_t3 .. "[1]==l then " .. v_t3 .. "[2]=" .. v_t2 .. " else " .. v_stk .. "[" .. v_t1 .. "]=" .. v_t2 .. " end end;"
        .. "return function(...)while true do local " .. v_ins .. "=s[" .. K_INSTR .. "][t]if not " .. v_ins .. " then break end;t=t+1;local " .. v_op .. "=" .. v_ins .. "[" .. K_OP .. "]" .. dispatchTree .. " end end end return a(" .. v_readP .. "(),{})();"
    local signature = "do local a=[[67fuscator 0.6.0]];return(function(a)local b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,bk,bl,bm,bn,bo,bq,br,bs,bt,bu,bv,by,bz,cf,cg,ch,ci,cj,ck,cl,cm,cn,co,cp,cq,cr=0 "
    local rawOut = signature .. main_cff .. " " .. factory .. "end)('" .. payload .. "');end;"

    return Minifier.Minify(rawOut), #tokens - 1, #rootProto.code
end

return VMGen
