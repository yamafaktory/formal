package main

import (
	"encoding/json"
	"os"
)

func read(input json.RawMessage, into ...any) {
	for at := range into {
		part := input
		if at+1 < len(into) {
			var pair [2]json.RawMessage
			if err := json.Unmarshal(input, &pair); err != nil {
				os.Exit(3)
			}
			part, input = pair[0], pair[1]
		}
		if err := json.Unmarshal(part, into[at]); err != nil {
			os.Exit(3)
		}
	}
}

func text(input json.RawMessage) string {
	var units []int
	read(input, &units)
	bytes := make([]byte, len(units))
	for at, unit := range units {
		bytes[at] = byte(unit)
	}
	return string(bytes)
}

func answer(name string, input json.RawMessage) (result any) {
	defer func() {
		if recover() != nil {
			result = nil
		}
	}()
	switch name {
	case "Celsius.Warmer":
		var c, by int8
		read(input, &c, &by)
		return Celsius(c).Warmer(by)
	case "IsZero":
		return IsZero([]byte(text(input)))
	case "Frame.Room":
		var held *struct {
			Body *struct {
				Head struct {
					Kind Celsius
					Size int
				}
				Size int
			}
			Last bool
		}
		var limit int
		read(input, &held, &limit)
		if held == nil {
			return (*Frame)(nil).Room(limit)
		}
		frame := Frame{Last: held.Last}
		if held.Body != nil {
			frame.Body = &Body{Head(held.Body.Head), held.Body.Size}
		}
		return frame.Room(limit)
	case "Fill":
		var kind int8
		var small, large, limit int
		var last bool
		read(input, &kind, &small, &large, &limit, &last)
		return Fill(kind, small, large, limit, last)
	}
	os.Exit(4)
	return nil
}

func main() {
	var given map[string][]json.RawMessage
	if err := json.NewDecoder(os.Stdin).Decode(&given); err != nil {
		os.Exit(2)
	}
	answers := map[string][]any{}
	for function, inputs := range given {
		answers[function] = []any{}
		for _, input := range inputs {
			answers[function] = append(answers[function], answer(os.Args[1], input))
		}
	}
	_ = json.NewEncoder(os.Stdout).Encode(answers)
}
