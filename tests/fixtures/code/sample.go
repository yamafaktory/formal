package sample

import "strconv"

func half(n int64) int64 {
	return n / 2
}

func classify(n int64) string {
	if half(n) < 60 {
		return "small"
	}
	return strconv.FormatInt(n, 10) + "big"
}
