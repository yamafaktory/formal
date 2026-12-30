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

func fault(err error) any {
	if err == nil {
		return nil
	}
	return "raised"
}

func answer(name string, input json.RawMessage) (result any) {
	defer func() {
		if recover() != nil {
			result = nil
			if name == "Check" {
				result = []any{}
			}
		}
	}()
	switch name {
	case "Digit":
		var c byte
		read(input, &c)
		n, err := Digit(c)
		return []any{n, fault(err)}
	case "Number":
		n, last, err := Number(text(input))
		return []any{n, []any{last, fault(err)}}
	case "Check":
		var s json.RawMessage
		var most int
		read(input, &s, &most)
		return []any{fault(Check(text(s), most))}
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
