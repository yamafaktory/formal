#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Point {
    pub x: i64,
    pub y: i32,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Pair(pub i64, pub bool);
#[derive(Clone, PartialEq, Debug)]
pub enum Shape {
    Round,
    Box { w: i64, h: i64 },
    Line(i64, Point),
    One(i32),
}
pub struct Outer {
    p: Point,
    n: i64,
}
impl Point {
    pub fn new(x: i64) -> Self {
        Self { x, y: 7 }
    }
    pub fn norm(&self, k: i64) -> i64 {
        self.x.wrapping_add(k)
    }
    pub fn mix(self, other: Point) -> Point {
        Point { y: 1, ..other }
    }
}
pub fn area(p: Point, s: &Shape) -> i64 {
    let q = Point { x: 1, ..p };
    let Point { x, y: z } = p;
    let t = Pair(1, z > 0);
    let mut r = Outer { p, n: 2 };
    r.p.x = 3;
    r.n += 1;
    match s {
        Shape::Round => {
            if t.1 {
                t.0
            } else {
                r.p.x + r.n
            }
        }
        Shape::Box { w, .. } if *w > 3 => *w / 2,
        Shape::Box { w: 1, h } => *h,
        Shape::Line(a, Point { x: 3, .. }) => *a,
        Shape::Line(..) => q.norm(x),
        Shape::One(v) => *v as i64,
        _ => p.norm(3) / 2 + Point::new(3).x,
    }
}
pub fn turn(s: Shape, k: i32) -> Shape {
    let p = Point::new(4);
    match s {
        Shape::Round => Shape::One(k),
        Shape::One(1) => Shape::Line(9, p.mix(Point { x: 2, y: k })),
        Shape::Box { w, h } => Shape::Box { w: h, h: w },
        other => {
            if other == Shape::One(2) {
                Shape::Round
            } else {
                other
            }
        }
    }
}
