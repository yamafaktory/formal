package main

import (
	"strings"
	"unicode/utf8"
)

const scheme = "http://"

func Host(url string) string {
	if !strings.HasPrefix(url, scheme) {
		return ""
	}
	rest := url[len(scheme):]
	for i := range rest {
		if rest[i] == '/' {
			return rest[:i]
		}
	}
	return strings.TrimSuffix(rest, "é\n")
}

func Upper(s string) int {
	n := 0
	for i, c := range s {
		if 'A' <= c && c <= 'Z' || c == utf8.RuneError {
			n += i
		}
	}
	return n
}

func Runes(s string) int32 {
	last := 'x'
	for _, c := range s {
		last = last*31 + c
	}
	return last
}

func Clip(s string, n int) string {
	if n < len(s) && utf8.RuneCountInString(s) > 1 {
		return s[:n] + `\` + "…"
	}
	return s
}

func Digits(b []byte, low string) (int, bool) {
	total := 0
	for i, c := range b {
		if c < '0' || c > '9' {
			return i, string(b) < low
		}
		total = total*10 + int(c-'0')
	}
	return total, strings.Index(low, string(b)) > 0
}
