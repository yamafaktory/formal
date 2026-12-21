function half(n::Int64)
    return div(n, 2)
end

function classify(n::Int64)
    if half(n) < 60
        return "small"
    end
    return string(abs(n)) * "big"
end
