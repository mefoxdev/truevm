// Text to and from a script. Run from bindings/go: go run ./examples/message
package main

import (
	"fmt"
	"log"
	"os"

	"truevm"
)

func main() {
	src, err := os.ReadFile("../../examples/embed/message.tl")
	if err != nil {
		log.Fatal(err)
	}
	module, err := truevm.Compile(string(src))
	if err != nil {
		log.Fatal(err)
	}
	host := truevm.Host{
		"nil:show str:text": func(args []truevm.Value) (int64, error) {
			fmt.Println(args[0])
			return 0, nil
		},
	}
	vm, err := module.New(host, truevm.Limits{})
	module.Close()
	if err != nil {
		log.Fatal(err)
	}
	defer vm.Close()

	// Text for the script.
	if _, err := vm.CallWith("found", truevm.Text("Лиса"), truevm.Int(1), truevm.Int(250)); err != nil {
		log.Fatal(err)
	}
	// Text from the script.
	if _, err := vm.Call("item-name", 7); err != nil {
		log.Fatal(err)
	}
	fmt.Println(vm.Result())
}
