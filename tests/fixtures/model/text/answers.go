package main

import (
	"encoding/json"
	"os"
)

func read(input json.RawMessage, into ...any) {
	parts := []json.RawMessage{input}
	if len(into) > 1 {
		if err := json.Unmarshal(input, &parts); err != nil {
			os.Exit(3)
		}
	}
	for at, part := range parts {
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

func numbers(text string) []int {
	units := []int{}
	for at := range len(text) {
		units = append(units, int(text[at]))
	}
	return units
}

func answer(name string, input json.RawMessage) (result any) {
	defer func() {
		if recover() != nil {
			result = nil
		}
	}()
	switch name {
	case "Host":
		return numbers(Host(text(input)))
	case "Upper":
		return Upper(text(input))
	case "Runes":
		return Runes(text(input))
	case "Clip":
		var s json.RawMessage
		var n int
		read(input, &s, &n)
		return numbers(Clip(text(s), n))
	case "Digits":
		var b, low json.RawMessage
		read(input, &b, &low)
		at, found := Digits([]byte(text(b)), text(low))
		return []any{at, found}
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
