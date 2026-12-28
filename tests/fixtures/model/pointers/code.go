package main

import "sync"

type Span struct {
	Low, High int
}

type Window struct {
	mu    sync.Mutex
	Size  int
	Used  uint8
	Span  *Span
	next  *Window
	names map[string]int
}

func (s *Span) Width() int { return s.High - s.Low }

func (s Span) Holds(n int) bool { return s.Low <= n && n < s.High }

func (w *Window) Free() int {
	if w == nil {
		return -1
	}
	if w.Span != nil && !w.Span.Holds(w.Size) {
		return w.Span.Width() / w.Size
	}
	s := Span{High: w.Size}
	return s.Width() - int(w.Used)
}

func (w *Window) Moved(by int) *Span {
	if by == 0 {
		return nil
	}
	s := *w.Span
	s.Low += by
	return &Span{s.Low, s.High + by}
}

func (w *Window) grow() { w.Size++ }

func (w *Window) Grown() int { w.grow(); return w.Size }

func (w *Window) last() bool { return w.next == nil }

func same(a, b *Span) bool { return a == b }

type Tagged struct {
	Tag any
	N   int
}

func copied(a, b Tagged) bool { return a == b }

func (w *Window) with(n int) *Window { return &Window{Size: n} }

func Nearest(a, b *Span, n int) int {
	p := a
	if a == nil || a.Low > n {
		p = b
	}
	low := p.Low
	if p.High < n {
		p = a
	}
	return p.Low - low + a.High + b.High
}
