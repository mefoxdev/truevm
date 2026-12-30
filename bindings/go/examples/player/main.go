// A struct lent to a script. Run from bindings/go: go run ./examples/player
package main

import (
	"fmt"
	"log"
	"os"

	"truevm"
)

// Player mirrors the script's struct: a number is an int64, a text is its length
// and room for the longest one, rounded up to 8 bytes.
type Player struct {
	NameLen int64
	Name    [16]byte
	HP      int64
	Coins   int64
}

const playerType = "(struct:player str[..16]:name int[0..100]:hp uint16:coins)"

func player(name string, hp, coins int64) Player {
	p := Player{HP: hp, Coins: coins}
	p.NameLen = int64(copy(p.Name[:], name))
	return p
}

func (p Player) String() string {
	return fmt.Sprintf("%s hp=%d coins=%d", p.Name[:p.NameLen], p.HP, p.Coins)
}

func main() {
	src, err := os.ReadFile("../../examples/embed/player.tl")
	if err != nil {
		log.Fatal(err)
	}
	module, err := truevm.Compile(string(src))
	if err != nil {
		log.Fatal(err)
	}
	host := truevm.Host{
		"nil:save player:p " + playerType: func(args []truevm.Value) (int64, error) {
			fmt.Println("save", truevm.StructsOf[Player](args[0])[0])
			return 0, nil
		},
	}
	vm, err := module.New(host, truevm.Limits{})
	module.Close()
	if err != nil {
		log.Fatal(err)
	}
	defer vm.Close()

	team := []Player{player("Лис", 50, 7), player("Ёж", 80, 30), player("Сова", 10, 5)}
	for i := 0; i < 2; i++ {
		if _, err := vm.CallWith("hit", truevm.Structs(team[:1]), truevm.Int(30)); err != nil {
			log.Fatal(err)
		}
	}
	fmt.Println("now", team[0])

	if _, err := vm.CallWith("richest", truevm.Structs(team)); err != nil {
		log.Fatal(err)
	}
	fmt.Println("richest:", vm.Result())

	team[0].HP = 101 // the type says 0..100
	if _, err := vm.CallWith("richest", truevm.Structs(team)); err != nil {
		fmt.Println(err)
	}
}
