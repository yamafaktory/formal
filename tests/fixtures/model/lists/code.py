def running(xs: list[int]) -> list[int]:
    sums = [0]
    for x in xs:
        sums.append(sums[-1] + x)
    sums[0] = len(xs)
    return sums


def placed(xs: list[int], at: int) -> list[int]:
    ys = xs[:]
    zs = ys + [at]
    ys[at] = 7
    ys += zs
    ys[-1] -= 1
    return ys
