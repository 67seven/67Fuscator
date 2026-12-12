local ProtoSerializer = {}

local function packU8(n) return string.char(n % 256) end
local function packU16(n) return string.char(math.floor(n / 256) % 256, n % 256) end

function ProtoSerializer.Serialize(proto)
    local chunks = {}
    chunks[#chunks + 1] = packU8(proto.numParams or 0)
    chunks[#chunks + 1] = packU8(proto.maxReg % 256)

    chunks[#chunks + 1] = packU16(#proto.upvalues)
    for _, u in ipairs(proto.upvalues) do
        chunks[#chunks + 1] = packU8(u.isLocal and 1 or 0)
        chunks[#chunks + 1] = packU16(u.index)
    end

    chunks[#chunks + 1] = packU16(#proto.constants)
    for _, k in ipairs(proto.constants) do
        if type(k) == "number" then
            chunks[#chunks + 1] = packU8(1)
            local s = string.format("%.17g", k)
            chunks[#chunks + 1] = packU16(#s)
            chunks[#chunks + 1] = s
        elseif type(k) == "string" then
            chunks[#chunks + 1] = packU8(2)
            chunks[#chunks + 1] = packU16(#k)
            chunks[#chunks + 1] = k
        elseif type(k) == "boolean" then
            chunks[#chunks + 1] = packU8(3)
            chunks[#chunks + 1] = packU8(k and 1 or 0)
        else
            chunks[#chunks + 1] = packU8(0)
        end
    end

    chunks[#chunks + 1] = packU16(#proto.code)
        for _, ins in ipairs(proto.code) do
        chunks[#chunks + 1] = packU8(ins.op)
        chunks[#chunks + 1] = packU16(ins.a)
        chunks[#chunks + 1] = packU16(ins.b)
        chunks[#chunks + 1] = packU16(ins.c)
        chunks[#chunks + 1] = packU8(0)
    end

    chunks[#chunks + 1] = packU16(#proto.protos)
    for _, child in ipairs(proto.protos) do
        chunks[#chunks + 1] = ProtoSerializer.Serialize(child)
    end
    return table.concat(chunks)
end

return ProtoSerializer
