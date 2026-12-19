local Lexer = require("lexer")
local Minifier = {}

local RESERVED = {
    ["gBits8"] = true,
    ["gBits16"] = true,
    ["Deserialize"] = true,
}

function Minifier.Minify(src)
    if #src == 0 then return "" end
    local tokens = Lexer.Tokenize(src)
    local out = {}
    local prevRaw = ""

    local function needsSpace(p, n)
        if p == "" or n == "" then return false end
        local lp = p:sub(-1)
        local fn = n:sub(1, 1)
        if lp:match("[%w_]") and fn:match("[%w_]") then return true end
        if lp:match("[%d]") and fn == "." then return true end
        if lp == "-" and fn == "-" then return true end
        if lp == "[" and (fn == "[" or fn == "=") then return true end
        return false
    end

    for _, tok in ipairs(tokens) do
        if tok.type == "EOF" then break end
        if needsSpace(prevRaw, tok.raw) then out[#out + 1] = " " end
        out[#out + 1] = tok.raw
        prevRaw = tok.raw
    end

    return table.concat(out)
end

return Minifier
