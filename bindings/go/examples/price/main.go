// The shop example for Go. Run from bindings/go: go run ./examples/price
package main

import (
	"errors"
	"fmt"
	"log"
	"os"

	"truevm"
)

var errNoItem = errors.New("no such item")

func main() {
	src, err := os.ReadFile("../../examples/embed/price.tl")
	if err != nil {
		log.Fatal(err)
	}
	warehouse := []int64{5, 500, 100}

	// 1. Source text to a module.
	module, err := truevm.Compile(string(src))
	if err != nil {
		log.Fatal(err)
	}
	defer module.Close()

	// 2. What the script may do, and how long it may run.
	host := truevm.Host{
		"uint32:stock uint16:item": func(args []int64) (int64, error) {
			if args[0] >= int64(len(warehouse)) {
				return 0, errNoItem
			}
			return warehouse[args[0]], nil
		},
	}

	// 3. An instance.
	vm, err := module.New(host, truevm.Limits{Fuel: 10_000})
	if err != nil {
		log.Fatal(err)
	}
	defer vm.Close()

	// 4. Calls.
	for _, q := range [][2]int64{{200, 0}, {200, 1}, {0, 1}, {200, 9}} {
		price, err := vm.Call("price", q[0], q[1])
		switch {
		case err == nil:
			fmt.Printf("price(%d, %d) = %d\n", q[0], q[1], price)
		case errors.Is(err, errNoItem):
			fmt.Printf("price(%d, %d): no such item\n", q[0], q[1])
		default:
			fmt.Printf("price(%d, %d): %v\n", q[0], q[1], err)
		}
	}
}
