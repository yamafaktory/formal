package main

import (
	"errors"
	"fmt"
	"io"
)

var ErrRange = errors.New("out of range")

var (
	ErrEmpty       = errors.New("empty")
	ErrLimit error = fmt.Errorf("more than %d", 9)
)

type Failure struct {
	At  int
	Why error
}

func (f *Failure) Error() string { return "failed" }

func Digit(c byte) (int, error) {
	if c < '0' || c > '9' {
		return 0, fmt.Errorf("%q is no digit: %w", c, ErrRange)
	}
	return int(c - '0'), nil
}

func Number(s string) (n int8, read int, err error) {
	if len(s) == 0 {
		err = ErrEmpty
		return
	}
	for i, c := range []byte(s) {
		d, err := Digit(c)
		if err != nil {
			return n, i, &Failure{At: i, Why: err}
		}
		n = n*10 + int8(d)
		read = i + 1
	}
	return
}

func Check(s string, most int) error {
	n, _, err := Number(s)
	if err != nil {
		return err
	}
	if _, err := Digit(s[0]); err != nil || int(n) == most {
		return io.EOF
	}
	var last *Failure
	if int(n) > most {
		return last
	}
	_ = most
	return nil
}
