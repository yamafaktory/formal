func half(_ n: Int) -> Int {
    return n / 2
}

func classify(_ n: Int) -> String {
    if half(n) < 60 {
        return "small"
    }
    return String(abs(n)) + "big"
}
