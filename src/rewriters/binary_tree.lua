local BinaryTree = {}

local function emit2Entry(e0, e1, varName)
    local v = math.random(1, 8)
    local c0, c1 = e0.enum, e1.enum
    if v == 1 then
        return "if " .. varName .. " > " .. c0 .. " then " .. e1.body .. " else " .. e0.body .. " end"
    elseif v == 2 then
        return "if " .. varName .. " == " .. c0 .. " then " .. e0.body .. " else " .. e1.body .. " end"
    elseif v == 3 then
        return "if " .. varName .. " < " .. c1 .. " then " .. e0.body .. " else " .. e1.body .. " end"
    elseif v == 4 then
        return "if " .. varName .. " ~= " .. c1 .. " then " .. e0.body .. " else " .. e1.body .. " end"
    elseif v == 5 then
        return "if " .. c1 .. " ~= " .. varName .. " then " .. e0.body .. " else " .. e1.body .. " end"
    elseif v == 6 then
        return "if " .. c0 .. " == " .. varName .. " then " .. e0.body .. " else " .. e1.body .. " end"
    elseif v == 7 then
        return "if " .. c0 .. " < " .. varName .. " then " .. e1.body .. " else " .. e0.body .. " end"
    else
        return "if " .. c1 .. " > " .. varName .. " then " .. e0.body .. " else " .. e1.body .. " end"
    end
end

function BinaryTree.build(entries, varName)
    if #entries == 1 then
        return entries[1].body
    elseif #entries == 2 then
        return emit2Entry(entries[1], entries[2], varName)
    else
        table.sort(entries, function(a, b) return a.enum < b.enum end)
        local mid = math.floor(#entries / 2)
        local left, right = {}, {}
        for i = 1, mid do left[i] = entries[i] end
        for i = mid + 1, #entries do right[i - mid] = entries[i] end
        local pivot = entries[mid].enum
        return "if " .. varName .. " <= " .. pivot .. " then " .. BinaryTree.build(left, varName)
            .. " else " .. BinaryTree.build(right, varName) .. " end"
    end
end

return BinaryTree
