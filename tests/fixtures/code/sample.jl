function half(n)
    return div(n, 2)
end

function classify(n)
    if half(n) < 60
        return "small"
    end
    return string(abs(n)) * "big"
end
