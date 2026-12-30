package main

import "sync"

type Celsius int8

func (c Celsius) Warmer(by int8) Celsius { return c + Celsius(by) }

func (c Celsius) Freezes() bool { return c <= 0 }

type Digits []byte

func (d Digits) Trimmed() Digits {
	for i, digit := range d {
		if digit != 0 {
			return d[i:]
		}
	}
	return nil
}

func (d Digits) Same(other Digits) bool {
	a, b := d.Trimmed(), other.Trimmed()
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func IsZero(b []byte) bool { return Digits(b).Same(Digits{0, 0}) }

type Head struct {
	Kind Celsius
	Size int
}

func (h Head) Total() int { return h.Size + 9 }

type Body struct {
	Head
	Size int
}

type Frame struct {
	*Body
	mu   sync.Mutex
	Last bool
}

func (f *Frame) Room(limit int) int {
	if f.Last || f.Kind.Warmer(1).Freezes() {
		return 0
	}
	return limit - f.Total() - f.Size - f.Body.Head.Size
}

func Fill(kind int8, small, large, limit int, last bool) int {
	b := Body{Head{Celsius(kind), small}, large}
	if b.Freezes() {
		return b.Total()
	}
	return limit - b.Size
}

func (b Body) Freezes() bool { return b.Kind.Freezes() && b.Total() > b.Size }
