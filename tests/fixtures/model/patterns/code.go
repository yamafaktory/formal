package main

func Kind(n int, m int8) (int, bool) {
	r := 0
	switch n {
	case 1, 2:
		return 1, true
	default:
		r = 5
	case 3:
		r = int(m)
	}
	switch {
	case n > 3 && m < 0:
		r++
	case n < 2:
		r--
	}
	switch k := n + 1; k {
	case 1:
		r *= 2
	}
	return r, m == 3
}

func Swap(n int, m int) int {
	a, b := m, n
	a, b = b, a
	_, ok := Kind(a, 3)
	if n := b; n > 1 && ok {
		return n - a
	}
	for i := 0; i < 3; i++ {
		switch i {
		case 1:
			continue
		}
		a += i
	}
	return a - n + b
}

func Three(n int8, m int8) (int8, int8, bool) {
	a, b, c := n, m, true
	switch n / m {
	case 0, 5, 7:
		c = false
	case m, -m:
		a *= 2
	}
	a, b, c = b, a, !c
	return a, b, c
}
