package main

import (
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"strings"
)

const vendored = "go1.27.5"

func main() {
	if version, _, _ := strings.Cut(runtime.Version(), "-X:"); version != vendored {
		fmt.Fprintf(os.Stderr, "bench/vendor/go holds %s, and this Go is %s\n", vendored, version)
		os.Exit(1)
	}
	function, inputs, answers, name := os.Args[1], os.Args[2], os.Args[3], os.Args[4]
	text, err := os.ReadFile(inputs)
	if err != nil {
		panic(err)
	}
	var given map[string][]json.RawMessage
	if err := json.Unmarshal(text, &given); err != nil {
		panic(err)
	}
	found := []any{}
	for _, value := range given[name] {
		switch function {
		case "Add64":
			var outer [2]json.RawMessage
			var x, y, carry uint64
			var inner [2]uint64
			if err := json.Unmarshal(value, &outer); err != nil {
				panic(err)
			}
			if err := json.Unmarshal(outer[0], &x); err != nil {
				panic(err)
			}
			if err := json.Unmarshal(outer[1], &inner); err != nil {
				panic(err)
			}
			y, carry = inner[0], inner[1]
			sum, out := bits.Add64(x, y, carry)
			found = append(found, []uint64{sum, out})
		default:
			panic("no function " + function)
		}
	}
	written, err := json.Marshal(map[string][]any{name: found})
	if err != nil {
		panic(err)
	}
	if err := os.WriteFile(answers, written, 0o644); err != nil {
		panic(err)
	}
}
