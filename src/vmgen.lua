local Lexer = require("lexer")
local Parser = require("parser")
local AstOptimizer = require("ast_optimizer")
local BytecodeCompiler = require("compiler")
local BytecodeOptimizer = require("bytecode_optimizer")
local ProtoSerializer = require("serializer")
local Minifier = require("minifier")

local VMGen = {}

local function bit_xor(a, b)
    local p, c = 1, 0
    while a > 0 or b > 0 do
        local ra, rb = a % 2, b % 2
        if ra ~= rb then c = c + p end
        a, b, p = (a - ra) / 2, (b - rb) / 2, p * 2
    end
    return c
end

local function toHex(str)
    local out = {}
    for i = 1, #str do
        out[i] = string.format("%02X", string.byte(str, i))
    end
    return table.concat(out)
end

local function generateCFF(blocks, stateVar)
    local count = #blocks
    local uniqueNums = {}
    local used = {}
    while #uniqueNums < (count + 1) do
        local r = math.random(10, 999)
        if not used[r] then
            used[r] = true
            table.insert(uniqueNums, r)
        end
    end
    local exitState = uniqueNums[count + 1]
    local stateItems = {}
    for i = 1, count do
        local nxt = (i == count) and exitState or uniqueNums[i + 1]
        table.insert(stateItems, {
            state = uniqueNums[i],
            code = blocks[i] .. ";" .. stateVar .. "=" .. nxt .. ";"
        })
    end
    table.insert(stateItems, { state = exitState, code = "break;" })
    table.sort(stateItems, function(a, b) return a.state < b.state end)

    local function buildTree(list)
        if #list == 1 then
            return list[1].code
        elseif #list == 2 then
            return "if " .. stateVar .. "<=" .. list[1].state .. " then " .. list[1].code .. " else " .. list[2].code .. " end"
        else
            local mid = math.floor(#list / 2)
            local left, right = {}, {}
            for i = 1, mid do table.insert(left, list[i]) end
            for i = mid + 1, #list do table.insert(right, list[i]) end
            return "if " .. stateVar .. "<=" .. list[mid].state .. " then " .. buildTree(left) .. " else " .. buildTree(right) .. " end"
        end
    end

    return "local " .. stateVar .. "=" .. uniqueNums[1] .. " while true do " .. buildTree(stateItems) .. " end"
end

local function buildDispatchTree(handlers, opVar)
    table.sort(handlers, function(a, b) return a.op < b.op end)
    local function build(list)
        if #list == 1 then
            return list[1].code
        elseif #list == 2 then
            return "if " .. opVar .. "<=" .. list[1].op .. " then " .. list[1].code .. " else " .. list[2].code .. " end"
        else
            local mid = math.floor(#list / 2)
            local left, right = {}, {}
            for i = 1, mid do left[#left + 1] = list[i] end
            for i = mid + 1, #list do right[#right + 1] = list[i] end
            return "if " .. opVar .. "<=" .. list[mid].op .. " then " .. build(left) .. " else " .. build(right) .. " end"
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
local function __at_check()
    local ok = true
    local function probe(fn)
        local success, result = pcall(fn)
        if not success or result == false then ok = false end
    end

    probe(function()
        if type(_G) ~= "table" then return false end
        if type(string) ~= "table" then return false end
        if type(table) ~= "table" then return false end
        if type(pcall) ~= "function" then return false end
        return true
    end)

    probe(function()
        if not getfenv or not setfenv then return true end
        local env = {val = 42}
        local fn = function() return val end
        setfenv(fn, env)
        if fn() ~= 42 then return false end
        env.val = 100
        if fn() ~= 100 then return false end
        return true
    end)

    probe(function()
        if not iscclosure then return true end
        if type(print) == "function" and not iscclosure(print) then return false end
        return true
    end)

    if not ok then
        local _fake = math.random(1, 4)
        if _fake == 1 then
            local _x = nil
            return _x.field
        elseif _fake == 2 then
            local _x = nil
            return _x()
        elseif _fake == 3 then
            local _x = {}
            return _x + 1
        else
            local _x = "str"
            return _x()
        end
    end
end
__at_check()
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
        -- Prep opcodes
        OP_PREP_ENV        = newOp(), OP_PREP_TOP       = newOp(), OP_PREP_LUPVALS   = newOp(),
        OP_PREP_VARARG     = newOp(), OP_PREP_PCOUNT    = newOp(), OP_PREP_STACK     = newOp(),
        OP_PREP_ARGS       = newOp(), OP_PREP_CONSTS    = newOp(), OP_PREP_PROTOS    = newOp(),
        OP_PREP_PARAMS     = newOp(), OP_PREP_STACKARGS = newOp(), OP_PREP_VARARGSIZE = newOp(),
    }

    local fullSource = ANTI_TAMPER_SOURCE .. "\n" .. sourceCode

    local tokens = Lexer.Tokenize(fullSource)
    local ast = Parser.Parse(tokens)
    ast = AstOptimizer.OptimizeBlock(ast)

    local rootProto = BytecodeCompiler.Compile(ast, ISA)
    BytecodeOptimizer.Optimize(rootProto, ISA)

    local rawBytecode = ProtoSerializer.Serialize(rootProto)

    local keys = {}
    for _ = 1, math.random(4, 7) do table.insert(keys, math.random(35, 245)) end
    local xored = {}
    for i = 1, #rawBytecode do
        xored[i] = string.char(bit_xor(string.byte(rawBytecode, i), keys[(i - 1) % #keys + 1]))
    end

    local payload = toHex(table.concat(xored))
    local padLen = math.floor(#rawBytecode * (0.15 + math.random() * 0.25))
    local padChars = {}
    local hexChars = "0123456789ABCDEF"
    for i = 1, padLen * 2 do
        local idx = math.random(1, 16)
        padChars[i] = hexChars:sub(idx, idx)
    end
    payload = payload .. table.concat(padChars)
    local keyListStr = "{" .. table.concat(keys, ",") .. "}"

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

    local v_state    = nextShortIdent()
    local v_bc       = nextShortIdent()
    local v_bd       = nextShortIdent()
    local v_be       = nextShortIdent()
    local v_bf       = nextShortIdent()
    local v_bg       = nextShortIdent()
    local v_bh       = nextShortIdent()
    local v_bi       = nextShortIdent()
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

    local bd_blocks = {
        "if " .. v_bg .. ">#" .. v_bc .. " then return nil end " .. v_bl .. "=v(g(" .. v_bc .. "," .. v_bg .. "," .. v_bg .. "),36)if not " .. v_bl .. " then return nil end",
        v_bg .. "=" .. v_bg .. "+1",
        v_bm .. "=v(g(" .. v_bc .. "," .. v_bg .. "," .. v_bg .. "+" .. v_bl .. "-1),36)",
        v_bg .. "=" .. v_bg .. "+" .. v_bl
    }
    local bd_cff = generateCFF(bd_blocks, v_bd_st)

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

    local rp_blocks = {
        v_pr .. "={" .. v_u8 .. "()," .. v_u8 .. "(),{},{},{},{}}",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[3][i]={" .. v_u8 .. "()," .. v_u16 .. "()}end",
        "for i=1," .. v_u16 .. "()do local " .. v_t1 .. "=" .. v_u8 .. "()if " .. v_t1 .. "==1 then local " .. v_t2 .. "=" .. v_u16 .. "()" .. v_pr .. "[4][i]=v(g(" .. v_cc .. ",p,p+" .. v_t2 .. "-1))p=p+" .. v_t2 .. " elseif " .. v_t1 .. "==2 then local " .. v_t2 .. "=" .. v_u16 .. "()" .. v_pr .. "[4][i]=g(" .. v_cc .. ",p,p+" .. v_t2 .. "-1)p=p+" .. v_t2 .. " elseif " .. v_t1 .. "==3 then " .. v_pr .. "[4][i]=(" .. v_u8 .. "()==1)else " .. v_pr .. "[4][i]=nil end end",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[5][i]={" .. v_u8 .. "()," .. v_u16 .. "()," .. v_u16 .. "()," .. v_u16 .. "()}p=p+1 end",
        "for i=1," .. v_u16 .. "()do " .. v_pr .. "[6][i]=" .. v_readP .. "()end"
    }
    local rp_cff = generateCFF(rp_blocks, v_rp_st)

    local handlers = {
        { op = ISA.OP_LOADK,     code = v_setreg .. "(" .. v_ins .. "[2],s[4][" .. v_ins .. "[3]]);" },
        { op = ISA.OP_LOADBOOL,  code = v_setreg .. "(" .. v_ins .. "[2]," .. v_ins .. "[3]~=0);" },
        { op = ISA.OP_LOADNIL,   code = v_setreg .. "(" .. v_ins .. "[2],nil);" },
        { op = ISA.OP_MOVE,      code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]]));" },
        { op = ISA.OP_GETGLOBAL, code = "local " .. v_t1 .. "=s[4][" .. v_ins .. "[3]];" .. v_setreg .. "(" .. v_ins .. "[2],w[" .. v_t1 .. "]~=nil and w[" .. v_t1 .. "]or _G[" .. v_t1 .. "]);" },
        { op = ISA.OP_SETGLOBAL, code = "w[s[4][" .. v_ins .. "[3]]]=" .. v_unbox .. "(x[" .. v_ins .. "[2]]);" },
        { op = ISA.OP_GETUPVAL,  code = v_setreg .. "(" .. v_ins .. "[2],e[" .. v_ins .. "[3]][2]);" },
        { op = ISA.OP_SETUPVAL,  code = "e[" .. v_ins .. "[2]][2]=" .. v_unbox .. "(x[" .. v_ins .. "[3]]);" },
        { op = ISA.OP_NEWTABLE,  code = v_setreg .. "(" .. v_ins .. "[2],{});" },
        { op = ISA.OP_GETTABLE,  code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])[" .. v_unbox .. "(x[" .. v_ins .. "[4]])]);" },
        { op = ISA.OP_SETTABLE,  code = v_unbox .. "(x[" .. v_ins .. "[2]])[" .. v_unbox .. "(x[" .. v_ins .. "[3]])]=" .. v_unbox .. "(x[" .. v_ins .. "[4]]);" },
        { op = ISA.OP_ADD,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])+" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_SUB,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])-" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MUL,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])*" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_DIV,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])/" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_IDIV,      code = v_setreg .. "(" .. v_ins .. "[2],d(" .. v_unbox .. "(x[" .. v_ins .. "[3]])/" .. v_unbox .. "(x[" .. v_ins .. "[4]])));" },
        { op = ISA.OP_MOD,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])%" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_POW,       code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])^" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_CONCAT,    code = v_setreg .. "(" .. v_ins .. "[2],c(" .. v_unbox .. "(x[" .. v_ins .. "[3]]))..c(" .. v_unbox .. "(x[" .. v_ins .. "[4]])));" },
        { op = ISA.OP_NOT,       code = v_setreg .. "(" .. v_ins .. "[2],not " .. v_unbox .. "(x[" .. v_ins .. "[3]]));" },
        { op = ISA.OP_UNM,       code = v_setreg .. "(" .. v_ins .. "[2],-" .. v_unbox .. "(x[" .. v_ins .. "[3]]));" },
        { op = ISA.OP_LEN,       code = v_setreg .. "(" .. v_ins .. "[2],#" .. v_unbox .. "(x[" .. v_ins .. "[3]]));" },
        { op = ISA.OP_EQ,        code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])==" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LT,        code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LE,        code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<=" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_JUMP,      code = "t=" .. v_ins .. "[2];" },
        { op = ISA.OP_JUMPIFNOT, code = "if not " .. v_unbox .. "(x[" .. v_ins .. "[2]])then t=" .. v_ins .. "[3]end;" },
        { op = ISA.OP_JUMPIF,    code = "if " .. v_unbox .. "(x[" .. v_ins .. "[2]])then t=" .. v_ins .. "[3]end;" },
        { op = ISA.OP_CLOSE,     code = "local " .. v_t1 .. "=x[" .. v_ins .. "[2]]if b(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==l then x[" .. v_ins .. "[2]]=" .. v_t1 .. "[2]end;" },
        {
            op = ISA.OP_CLOSURE,
            code = "local " .. v_t1 .. "=s[6][" .. v_ins .. "[3]]local " .. v_t2 .. "={}for i=1,#" .. v_t1 .. "[3]do local " .. v_t3 .. "=" .. v_t1 .. "[3][i]if " .. v_t3 .. "[1]==1 then local " .. v_bc .. "=x[" .. v_t3 .. "[2]]if b(" .. v_bc .. ")~='table'or " .. v_bc .. "[1]~=l then " .. v_bc .. "={l," .. v_bc .. "}x[" .. v_t3 .. "[2]]=" .. v_bc .. " end;" .. v_t2 .. "[i]=" .. v_bc .. " else " .. v_t2 .. "[i]=e[" .. v_t3 .. "[2]]end end;" .. v_setreg .. "(" .. v_ins .. "[2],{k," .. v_t1 .. "," .. v_t2 .. "});"
        },
        {
            op = ISA.OP_CALL,
            code = "local " .. v_t1 .. "=" .. v_unbox .. "(x[" .. v_ins .. "[2]])local " .. v_t2 .. "=" .. v_ins .. "[3]local " .. v_t3 .. "=" .. v_ins .. "[4]if b(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==k then o[#o+1]={s,t,x,e," .. v_ins .. "[2]," .. v_t3 .. "}local " .. v_bc .. "={}for i=1," .. v_t2 .. " do " .. v_bc .. "[i-1]=" .. v_unbox .. "(x[" .. v_ins .. "[2]+i])end;s=" .. v_t1 .. "[2]t=1;x=" .. v_bc .. ";e=" .. v_t1 .. "[3]else local " .. v_bc .. "={}for i=1," .. v_t2 .. " do " .. v_bc .. "[i]=" .. v_unbox .. "(x[" .. v_ins .. "[2]+i])end;local " .. v_bd .. "={" .. v_t1 .. "(z(" .. v_bc .. ",1," .. v_t2 .. "))}for i=1," .. v_t3 .. " do " .. v_setreg .. "(" .. v_ins .. "[2]+i-1," .. v_bd .. "[i])end end;"
        },
        {
            op = ISA.OP_RETURN,
            code = "local " .. v_t1 .. "={}for i=1," .. v_ins .. "[3]do " .. v_t1 .. "[i]=" .. v_unbox .. "(x[" .. v_ins .. "[2]+i-1])end;if #o==0 then do return z(" .. v_t1 .. ",1," .. v_ins .. "[3])end else local " .. v_t2 .. "=o[#o]o[#o]=nil;s=" .. v_t2 .. "[1]t=" .. v_t2 .. "[2]x=" .. v_t2 .. "[3]e=" .. v_t2 .. "[4]for i=1," .. v_t2 .. "[6]do " .. v_setreg .. "(" .. v_t2 .. "[5]+i-1," .. v_t1 .. "[i])end end;"
        },
        { op = ISA.OP_HALT,      code = "break;" },
        -- Prep opcodes (no-ops in this VM)
        { op = ISA.OP_PREP_ENV,        code = "local _" .. v_t1 .. "=1;" },
        { op = ISA.OP_PREP_TOP,        code = "local _" .. v_t1 .. "=2;" },
        { op = ISA.OP_PREP_LUPVALS,    code = "local _" .. v_t1 .. "=3;" },
        { op = ISA.OP_PREP_VARARG,     code = "local _" .. v_t1 .. "=4;" },
        { op = ISA.OP_PREP_PCOUNT,     code = "local _" .. v_t1 .. "=5;" },
        { op = ISA.OP_PREP_STACK,      code = "local _" .. v_t1 .. "=6;" },
        { op = ISA.OP_PREP_ARGS,       code = "local _" .. v_t1 .. "=7;" },
        { op = ISA.OP_PREP_CONSTS,     code = "local _" .. v_t1 .. "=8;" },
        { op = ISA.OP_PREP_PROTOS,     code = "local _" .. v_t1 .. "=9;" },
        { op = ISA.OP_PREP_PARAMS,     code = "local _" .. v_t1 .. "=10;" },
        { op = ISA.OP_PREP_STACKARGS,  code = "local _" .. v_t1 .. "=11;" },
        { op = ISA.OP_PREP_VARARGSIZE, code = "local _" .. v_t1 .. "=12;" },
        -- B/C/BC variants for arithmetic/comparison (share same handler body as base)
        { op = ISA.OP_ADD + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])+" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_ADD + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])+" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_ADD + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])+" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_SUB + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])-" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_SUB + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])-" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_SUB + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])-" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MUL + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])*" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MUL + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])*" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MUL + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])*" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_DIV + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])/" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_DIV + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])/" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_DIV + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])/" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MOD + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])%" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MOD + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])%" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_MOD + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])%" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_POW + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])^" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_POW + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])^" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_POW + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])^" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_CONCAT + 1000, code = v_setreg .. "(" .. v_ins .. "[2],c(" .. v_unbox .. "(x[" .. v_ins .. "[3]]))..c(" .. v_unbox .. "(x[" .. v_ins .. "[4]])));" },
        { op = ISA.OP_CONCAT + 2000, code = v_setreg .. "(" .. v_ins .. "[2],c(" .. v_unbox .. "(x[" .. v_ins .. "[3]]))..c(" .. v_unbox .. "(x[" .. v_ins .. "[4]])));" },
        { op = ISA.OP_CONCAT + 3000, code = v_setreg .. "(" .. v_ins .. "[2],c(" .. v_unbox .. "(x[" .. v_ins .. "[3]]))..c(" .. v_unbox .. "(x[" .. v_ins .. "[4]])));" },
        { op = ISA.OP_EQ + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])==" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_EQ + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])==" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_EQ + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])==" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LT + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LT + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LT + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LE + 1000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<=" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LE + 2000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<=" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
        { op = ISA.OP_LE + 3000, code = v_setreg .. "(" .. v_ins .. "[2]," .. v_unbox .. "(x[" .. v_ins .. "[3]])<=" .. v_unbox .. "(x[" .. v_ins .. "[4]]));" },
    }

    local fakeCount = math.floor(#payload / 200)
    if fakeCount > 100 then fakeCount = 100 end
    if fakeCount < 20 then fakeCount = 20 end
    for i = 1, fakeCount do
        table.insert(handlers, {
            op = 10000 + i,
            code = "local _" .. v_t1 .. "=" .. i .. ";"
        })
    end

    local dispatchTree = buildDispatchTree(handlers, v_op)

    local main_blocks = {
        "y,f,g,q,j,w,m,n,z,v,u,b,c,d=string.byte,string.char,string.sub,table.concat,math.ldexp,(getfenv and getfenv())or _ENV or _G,setmetatable,select,unpack or table.unpack,tonumber,next,type,tostring,math.floor",
        "h=function(a,j)local r,v " .. h_cff .. " return v end",
        "r=function(" .. v_bc .. ")local " .. v_be .. "={}for i=1,#" .. v_bc .. ",2 do " .. v_be .. "[#" .. v_be .. "+1]=f(v(g(" .. v_bc .. ",i,i+1),16))end return q(" .. v_be .. ") end",
        "ba=r(a)",
        v_ca .. "=" .. keyListStr .. ";" .. v_cb .. "={}for i=1,#ba do " .. v_cb .. "[i]=f(h(y(ba,i,i)," .. v_ca .. "[(i-1)%#" .. v_ca .. "+1]))end;" .. v_cc .. "=q(" .. v_cb .. ");p=1;k={};l={}",
        v_u8 .. "=function()local " .. v_t1 .. "=y(" .. v_cc .. ",p)or 0;p=p+1 return " .. v_t1 .. " end;" .. v_u16 .. "=function()local " .. v_t1 .. "," .. v_t2 .. "=y(" .. v_cc .. ",p)or 0,y(" .. v_cc .. ",p+1)or 0;p=p+2 return " .. v_t1 .. "*256+" .. v_t2 .. " end",
        v_readP .. "=function()local " .. v_pr .. " " .. rp_cff .. " return " .. v_pr .. " end",
        "s=" .. v_readP .. "();o={};t=1;x={};e={};" .. v_unbox .. "=function(" .. v_t1 .. ")return(b(" .. v_t1 .. ")=='table'and " .. v_t1 .. "[1]==l)and " .. v_t1 .. "[2]or " .. v_t1 .. " end;" .. v_setreg .. "=function(" .. v_t1 .. "," .. v_t2 .. ")local " .. v_t3 .. "=x[" .. v_t1 .. "]if b(" .. v_t3 .. ")=='table'and " .. v_t3 .. "[1]==l then " .. v_t3 .. "[2]=" .. v_t2 .. " else x[" .. v_t1 .. "]=" .. v_t2 .. " end end",
        "while true do local " .. v_ins .. "=s[5][t]if not " .. v_ins .. " then break end;t=t+1;local " .. v_op .. "=" .. v_ins .. "[1]" .. dispatchTree .. " end"
    }

    local main_cff = "local " .. v_ca .. "," .. v_cb .. "," .. v_cc .. "," .. v_u8 .. "," .. v_u16 .. "," .. v_readP .. "," .. v_unbox .. "," .. v_setreg .. " " .. generateCFF(main_blocks, v_state)
    local signature = "do return(function(a)local b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,ba "
    local rawOut = signature .. main_cff .. " end)('" .. payload .. "');end;"

    local header = "--[[\n67Fuscator:tm: obfuscation; Version 1.0.0\n]]\n"
    return header .. Minifier.Minify(rawOut), #tokens - 1, #rootProto.code
end

return VMGen
