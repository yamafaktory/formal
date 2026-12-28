def kind(n: int, p: tuple[int, bool]) -> tuple[int, bool]:
    a, b = p
    match n:
        case 1 | 2:
            return 1, True
        case -3:
            a = 9
        case x if x > 4:
            return (x, False)
        case _:
            a, b = n, not b
    (a, c) = a + 1, a
    return a + c, b
def fib(n: int) -> int:
    a, b = 0, 1
    for i in range(5):
        a, b = b, a + b
        match a:
            case 1:
                b = b + n
    return a
def three(n: int, m: int) -> tuple[int, int, bool]:
    a, b, c = n, m, True
    match (a, b):
        case (1, 2) | (2, 1) | (0, 0):
            c = False
        case (x, 3):
            a = x + 1
        case _:
            b = a // m
    a, b, c = b, a, not c
    return a, b, c
