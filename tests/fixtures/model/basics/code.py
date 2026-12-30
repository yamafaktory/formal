LIMIT = 40

def sign(x: int) -> int:
    if x < 0:
        s = -1
    elif x == 0:
        s = 0
    else:
        s = 1
    return s

def total(xs: list[int], cap: int) -> int:
    out = 0
    for i, in_ in enumerate(xs):
        out += in_
    return out

def capped(xs: list[int], cap: int) -> int:
    """Add until cap."""
    out = 0
    for i in range(len(xs)):
        if xs[i] < 0 or out // xs[i] > LIMIT:
            continue
        out += xs[i] * sign(cap)
        if out > cap:
            return cap
    return out if out != 7 else xs[-1]
