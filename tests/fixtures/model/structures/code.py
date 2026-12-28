from dataclasses import dataclass
from enum import Enum


@dataclass
class Point:
    """A point."""
    x: int
    y: int

    def norm(self, k: int) -> int:
        return self.x + k


class Color(Enum):
    RED = 1
    GREEN = 2
    BLUE = 3


def move(p: Point, c: Color) -> Point:
    q = Point(1, y=2)
    if c == Color.RED:
        return q
    match p:
        case Point(x=1, y=b):
            return Point(b, 1)
        case Point(a, 0):
            return Point(y=a, x=q.x)
    if p == q or c != Color.BLUE:
        return Point(p.norm(3), p.y // p.x)
    return p


def turn(c: Color, n: int) -> Color:
    match c:
        case Color.RED:
            return Color.GREEN
        case Color.GREEN if n > 2:
            return Color.BLUE
    return Color.RED if n == 0 else c
