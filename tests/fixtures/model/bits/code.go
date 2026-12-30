package main

type Level int8

const (
	Low Level = iota - 1
	Middle

	// High comes third.
	High
	_
	Top
)

const (
	Read = 1 << iota
	Write
	Execute
	All = Read | Write | Execute
)

const huge = 1 << 70
const half = huge/2 - 1<<68
const small = half >> 65

func Shifts(a int32, by int8) int32 {
	return a<<by ^ a>>by
}

func Allowed(mode uint8, level Level) int {
	if level > Middle && mode&Execute == 0 {
		return small + 1<<mode
	}
	if level == Top || mode&^All != 0 {
		return ^int(mode) & 0x1f
	}
	mode ^= Write
	mode <<= 3
	mode &^= Read << 4
	return int(^mode|1) + int(High)
}
