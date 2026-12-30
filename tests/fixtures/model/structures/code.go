package main

type Kind int8
type Point struct {
	X, Y int
	Ok   bool
}
type Outer struct {
	P Point
	N int8
}

func (p Point) Norm(k int) int { return p.X + k }

func Move(p Point, k Kind) Outer {
	q := Point{X: 1, Y: p.Y}
	r := Point{1, 2, true}
	var z Point
	q.X = 3
	q.Y += r.X
	o := Outer{P: p}
	c := o
	c.P.X++
	c.N -= int8(k)
	if k == 4 {
		return Outer{P: z, N: int8(Kind(300 / p.X))}
	}
	if p == r || q.Ok {
		return Outer{P: Point{X: p.Norm(3)}}
	}
	o.N = c.N
	o.P.Y = c.P.X + q.Y
	return o
}
