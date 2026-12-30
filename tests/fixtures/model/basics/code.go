package main

const limit = 40

func sign(x int64) int64 {
	if x < 0 {
		return -1
	} else if x == 0 {
		return 0
	}
	return 1
}
func capped(xs []int64, cap int64) int64 {
	var out int64 = 0
	for i := 0; i < len(xs); i++ {
		if xs[i] < 0 || out/xs[i] > limit {
			continue
		}
		out += xs[i] * sign(cap)
		if out > cap {
			return cap
		}
	}
	return out
}
