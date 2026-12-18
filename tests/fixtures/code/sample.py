def half(n):
    return n // 2


def classify(n):
    if half(n) < 60:
        return "small"
    return str(abs(n)) + "big"
