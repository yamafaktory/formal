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

func answer(name string, input json.RawMessage) (result any) {
	defer func() {
		if recover() != nil {
			result = nil
		}
	}()
	switch name {
	case "Shifts":
		var a int32
		var by int8
		read(input, &a, &by)
		return Shifts(a, by)
	case "Allowed":
		var mode uint8
		var level Level
		read(input, &mode, &level)
		return Allowed(mode, level)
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
