def last_seen(n: int) -> int:
    i = 7
    for i in range(n):
        pass
    return i


def loop_changed(n: int) -> int:
    total = 0
    for i in range(n):
        i = i * 2
        total += i
    return total
