package main

type Cell struct {
	Row  []int
	Seen bool
}

func Running(xs []int) []int {
	sums := make([]int, len(xs), len(xs)+1)
	for i := range xs {
		sums[i] = xs[i]
		if i > 0 {
			sums[i] += sums[i-1]
		}
	}
	return append(sums, len(xs))
}

func quoted(dst []byte, c byte) []byte {
	if c == '"' || c == '\\' {
		dst = append(dst, '\\')
	}
	return append(dst, c)
}

func Quote(dst []byte, s string) []byte {
	dst = append(dst, '"')
	for _, c := range []byte(s) {
		dst = quoted(dst, c)
	}
	return append(dst, `" `...)
}

func Marked(xs []int, at int) []Cell {
	cells := []Cell{Cell{Row: xs}, Cell{}}
	cells[at].Seen = true
	cells[at].Row = append([]int{at}, xs...)
	return cells
}
