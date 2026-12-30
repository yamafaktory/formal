MASK = 0xFF


def mix(a: int, b: int) -> int:
    h = a ^ b >> 3
    h = h << 5 | ~h & MASK
    h &= ~(b | 6)
    h >>= 1
    return h


def shifted(a: int, by: int) -> int:
    return a >> by


def either(a: bool, b: bool, n: int) -> bool:
    return a ^ b | (n & 1 == 1) & a


def grown(a: int, by: int) -> int:
    return a << by
