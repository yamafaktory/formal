local function half(n)
  return n // 2
end

function classify(n)
  if half(n) < 60 then
    return "small"
  end
  return tostring(math.abs(n)) .. "big"
end
