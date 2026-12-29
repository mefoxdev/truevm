// An array lent to a script. Run from bindings/go: go run ./examples/poison
package main

import (
	"fmt"
	"log"
	"os"

	"truevm"
)

func main() {
	src, err := os.ReadFile("../../examples/embed/poison.tl")
	if err != nil {
		log.Fatal(err)
	}
	module, err := truevm.Compile(string(src))
	if err != nil {
		log.Fatal(err)
	}
	vm, err := module.New(nil, truevm.Limits{})
	module.Close()
	if err != nil {
		log.Fatal(err)
	}
	defer vm.Close()

	hp := []uint8{100, 30, 55, 8}
	poison := func(dose int64) {
		alive, err := vm.CallWith("poison", truevm.Array(hp), truevm.Int(dose))
		if err != nil {
			fmt.Print(err) // hp is as it was before the call
		} else {
			fmt.Print("alive: ", alive)
		}
		fmt.Print(", hp:")
		for _, x := range hp {
			fmt.Print(" ", x)
		}
		fmt.Println()
	}
	poison(30)
	poison(30)
	hp[2] = 101 // the script was promised 0..100
	poison(30)
}
