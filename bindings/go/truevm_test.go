package truevm

import (
	"errors"
	"io"
	"runtime"
	"slices"
	"strings"
	"testing"
)

func instance(t testing.TB, src string, host Host, limits Limits) *Instance {
	t.Helper()
	m, err := Compile(src)
	if err != nil {
		t.Fatal(err)
	}
	defer m.Close()
	vm, err := m.New(host, limits)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(vm.Close)
	return vm
}

func wantKind(t *testing.T, err error, kind Kind, text string) {
	t.Helper()
	if !errors.Is(err, kind) || !strings.Contains(err.Error(), text) {
		t.Fatalf("got %v, want kind %d with %q", err, int(kind), text)
	}
}

func TestSignaturesAndBytecode(t *testing.T) {
	m, err := Compile("(extern int[0..9]:dice uint8:n) (fn:add int12:a int12:b (+ a b))")
	if err != nil {
		t.Fatal(err)
	}
	code := m.Bytecode()
	m.Close()
	m.Close()
	if _, err := m.New(nil, Limits{}); err == nil {
		t.Fatal("a closed module was used")
	}
	m, err = Load(code)
	if err != nil {
		t.Fatal(err)
	}
	defer m.Close()
	if got := m.Exports(); len(got) != 1 || got[0].String() != "int[-4096..4094]:add int12 int12" {
		t.Fatal(got)
	}
	if got := m.Imports(); len(got) != 1 || got[0].Name != "dice" || got[0].Result != "int[0..9]" {
		t.Fatal(got)
	}
	_, err = Load(code[:len(code)-1])
	wantKind(t, err, BadBytecode, "truncated")
}

func TestErrors(t *testing.T) {
	_, err := Compile("(fn:f int8:a (/ 1 a))")
	wantKind(t, err, CompileError, "1:19: cannot prove the divisor")
	_, err = Compile("")
	if err != nil {
		t.Fatal(err)
	}

	m, _ := Compile("(extern int8:x) (fn:f (x))")
	defer m.Close()
	_, err = m.New(nil, Limits{})
	wantKind(t, err, LinkError, "did not grant x")
	_, err = m.New(Host{"int:x": HostFunc(func([]int64) (int64, error) { return 0, nil })}, Limits{})
	wantKind(t, err, BadArgument, "needs a size")

	vm := instance(t, "(fn:f int8:a (requires (> a 0)) a) (fn:spin (while true 1)) (fn:first int8[2]:xs (at xs 0))", nil, Limits{Fuel: 1000})
	_, err = vm.Call("f", 0)
	wantKind(t, err, RequiresBroken, "requires of f")
	_, err = vm.Call("f", 1000)
	wantKind(t, err, OutOfRange, "1000")
	_, err = vm.Call("f")
	wantKind(t, err, WrongCount, "expected 1")
	_, err = vm.Call("first", 0)
	wantKind(t, err, BadArgument, "argument 1 must be int8[2], but it is a number")
	_, err = vm.Call("spin")
	wantKind(t, err, OutOfFuel, "fuel")
	if vm.FuelUsed() != 1000 {
		t.Fatal(vm.FuelUsed())
	}
	if v, err := vm.Call("f", 5); v != 5 || err != nil {
		t.Fatal(v, err)
	}
	vm.Close()
	vm.Close()
	_, err = vm.Call("f", 5)
	wantKind(t, err, BadArgument, "closed")
}

func TestHostFunctions(t *testing.T) {
	var vm *Instance
	mode := "ok"
	vm = instance(t, "(extern int8:ask int8:a) (fn:f int8:a (+ 1 (ask a)))", Host{
		"int8:ask int8:a": func(a []int64) (int64, error) {
			switch mode {
			case "error":
				return 0, io.ErrUnexpectedEOF
			case "panic":
				panic("boom")
			case "lie":
				return 1000, nil
			case "again":
				_, err := vm.Call("f", 1)
				return 0, err
			}
			return a[0] * 2, nil
		},
	}, Limits{})
	if v, err := vm.Call("f", 20); v != 41 || err != nil {
		t.Fatal(v, err)
	}
	mode = "error"
	_, err := vm.Call("f", 1)
	wantKind(t, err, HostError, "unexpected EOF")
	if !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatal("the cause was lost")
	}
	mode = "again"
	_, err = vm.Call("f", 1)
	wantKind(t, err, HostError, "already running")
	mode = "lie"
	_, err = vm.Call("f", 1)
	wantKind(t, err, OutOfRange, "1000")
	mode = "panic"
	func() {
		defer func() {
			if p := recover(); p != "boom" {
				t.Fatal(p)
			}
		}()
		vm.Call("f", 1)
		t.Fatal("the panic was swallowed")
	}()
	mode = "ok"
	if v, err := vm.Call("f", 1); v != 3 || err != nil {
		t.Fatal("unusable after a panic:", v, err)
	}
}

func TestInstancesAreIndependent(t *testing.T) {
	m, err := Compile("(extern uint32:id) (fn:f uint16:n (let (uint32:x 0) (for i 0 n (set x (id))) x))")
	if err != nil {
		t.Fatal(err)
	}
	defer m.Close()
	done := make(chan error)
	for id := int64(0); id < 8; id++ {
		go func() {
			vm, err := m.New(Host{"uint32:id": func([]int64) (int64, error) { return id, nil }}, Limits{})
			if err == nil {
				defer vm.Close()
				var v int64
				if v, err = vm.Call("f", 2000); err == nil && v != id {
					err = errors.New("instances share state")
				}
			}
			done <- err
		}()
	}
	for i := 0; i < 8; i++ {
		if err := <-done; err != nil {
			t.Error(err)
		}
	}
}

func BenchmarkCall(b *testing.B) {
	vm := instance(b, "(fn:f int8:a a)", nil, Limits{})
	for i := 0; i < b.N; i++ {
		vm.Call("f", 1)
	}
}

func BenchmarkHostCall(b *testing.B) {
	vm := instance(b, "(extern int8:g int8:a) (fn:f uint32:n (for i 0 n (g 1)))",
		Host{"int8:g int8": func(a []int64) (int64, error) { return a[0], nil }}, Limits{Fuel: 1 << 60})
	if _, err := vm.Call("f", int64(b.N)); err != nil {
		b.Fatal(err)
	}
}

type cell uint8

func TestArrays(t *testing.T) {
	vm := instance(t, `(extern nil:peek)
		(fn:scale int64[]:xs int8:by (for i 0 (len xs) (set (at xs i) (wrap:int64 (* (at xs i) by)))))
		(fn:flip bool[3]:xs (for i 0 3 (set (at xs i) (not (at xs i)))) (len xs))
		(fn:late uint8[]:xs (for i 0 (len xs) (set (at xs i) 1)) (peek) (while true 1))
		(fn:sum int32[]:xs (let (int32:s 0) (for i 0 (len xs) (set s (wrap:int32 (+ s (at xs i))))) s))`,
		Host{"nil:peek": func([]int64) (int64, error) { runtime.GC(); return 0, nil }}, Limits{Fuel: 10_000})

	scale(t, vm, []int8{1, -2, 3}, []int8{-3, 6, -9})
	scale(t, vm, []uint16{}, []uint16{})
	scale(t, vm, []int{1 << 40}, []int{-3 << 40})
	scale(t, vm, []int32{7}, []int32{-21})
	scale(t, vm, []int64{-7}, []int64{21})
	flags := []bool{true, false, true}
	if n, err := vm.CallWith("flip", Array(flags)); n != 3 || err != nil || !slices.Equal(flags, []bool{false, true, false}) {
		t.Fatal(n, err, flags)
	}

	// Whatever goes wrong, the slice stays as it was.
	cells := []cell{1, 200, 3}
	_, err := vm.CallWith("scale", Array(cells), Int(2))
	wantKind(t, err, OutOfRange, "400")
	_, err = vm.CallWith("late", Array(cells))
	wantKind(t, err, OutOfFuel, "fuel")
	_, err = vm.CallWith("flip", Array(cells))
	wantKind(t, err, OutOfRange, "200")
	_, err = vm.CallWith("flip", Array(cells[:2]))
	wantKind(t, err, BadArgument, "argument 1 must be bool[3], but it is an array of 2")
	_, err = vm.CallWith("scale", Array(cells), Array(cells))
	wantKind(t, err, BadArgument, "argument 2 must be int8, but it is an array of 3")
	if !slices.Equal(cells, []cell{1, 200, 3}) {
		t.Fatal(cells)
	}
}

func scale[T Element](t *testing.T, vm *Instance, xs, want []T) {
	t.Helper()
	if _, err := vm.CallWith("scale", Array(xs), Int(-3)); err != nil || !slices.Equal(xs, want) {
		t.Fatalf("%T: %v %v, want %v", xs, err, xs, want)
	}
}

func TestText(t *testing.T) {
	var said []string
	var kept []Value
	show := func(args []Value) (int64, error) {
		if args[0].String() == "bad" {
			return 0, io.ErrUnexpectedEOF
		}
		said = append(said, args[0].String())
		kept = append(kept, args[0])
		return 0, nil
	}
	vm := instance(t, `(extern nil:show str:text) (extern int8:mix int8[]:a bool[2]:b uint33[]:c int16:d)
		(fn:greet str:name uint16:hp (show (type:str "Привет, " name "! HP: " hp)) (show name))
		(fn:name uint8:item (if (= item 0) "меч" (type:str "№" item)))
		(fn:cut str:s (slice s 0 (check:int[0..3] (len s))))
		(fn:mixed int16:x (mix (type:int8[] -1 5) (type:bool[] true false) (type:uint33[] 5000000000) x))
		(fn:five 5)`,
		Host{"nil:show str:text": show, "int8:mix int8[] bool[2] uint33[] int16": HostFuncWith(func(a []Value) (int64, error) {
			if !slices.Equal(a[0].Ints(), []int64{-1, 5}) || !slices.Equal(a[1].Ints(), []int64{1, 0}) || a[2].String() != "[5000000000]" {
				t.Error(a)
			}
			if a[3].Int() == 99 {
				panic("on purpose")
			}
			return a[3].Int() + int64(a[0].Len()), nil
		})}, Limits{})

	name := "Фокс"
	if _, err := vm.CallWith("greet", Text(name), Int(7)); err != nil {
		t.Fatal(err)
	}
	if _, err := vm.CallWith("greet", Text("\xff"), Int(0)); err != nil {
		t.Fatal(err)
	}
	if want := []string{"Привет, Фокс! HP: 7", "Фокс", "Привет, \xff! HP: 0", "\xff"}; !slices.Equal(said, want) {
		t.Fatalf("%q", said)
	}
	if kept[0].String() != said[0] { // a Value outlives the call
		t.Fatal(kept[0])
	}
	_, err := vm.CallWith("greet", Text("bad"), Int(1))
	if !errors.Is(err, io.ErrUnexpectedEOF) || !errors.Is(err, HostError) {
		t.Fatal(err)
	}

	for item, want := range []string{"меч", "№1"} {
		if n, err := vm.Call("name", int64(item)); err != nil || int(n) != len(want) || vm.Result().String() != want {
			t.Fatal(n, err, vm.Result())
		}
	}
	_, err = vm.CallWith("cut", Text("long"))
	wantKind(t, err, OutOfRange, "4")
	if vm.Result().Len() != 0 {
		t.Fatal(vm.Result())
	}
	if n, err := vm.Call("five"); n != 5 || err != nil || vm.Result().Len() != 0 {
		t.Fatal(n, err)
	}

	if n, err := vm.Call("mixed", 7); n != 9 || err != nil {
		t.Fatal(n, err)
	}
	func() {
		defer func() {
			if recover() != "on purpose" {
				t.Fatal("the panic got lost")
			}
		}()
		vm.Call("mixed", 99)
	}()

	m, err := Compile("(extern nil:show str:text) (show \"a\")")
	if err != nil {
		t.Fatal(err)
	}
	defer m.Close()
	_, err = m.New(Host{"nil:show str:text": func([]int64) (int64, error) { return 0, nil }}, Limits{})
	wantKind(t, err, BadArgument, "show takes an array")
	_, err = m.New(Host{"nil:show str:text": func(string) {}}, Limits{})
	wantKind(t, err, BadArgument, "want a HostFunc or a HostFuncWith, got func(string)")
}

func BenchmarkShow(b *testing.B) {
	vm := instance(b, `(extern nil:show str:text) (fn:f uint32:n (for i 0 n (show "forty bytes of text, more or less, here")))`,
		Host{"nil:show str:text": func([]Value) (int64, error) { return 0, nil }}, Limits{Fuel: 1 << 60})
	if _, err := vm.Call("f", int64(b.N)); err != nil {
		b.Fatal(err)
	}
}

type pet struct {
	Age     int64
	NameLen int64
	Name    [8]byte
	Marks   [4]uint16
}

func TestStructs(t *testing.T) {
	const decl = "(struct:pet uint8:age str[..5]:name uint16[3]:marks)"
	var seen []pet
	src := decl + `(extern nil:see pet[]:all)
		(fn:grow pet:p (set (at:age p) (clamp:uint8 (+ (at:age p) 1))) (set (at:name p) "yz") (set (at (at:marks p) 2) 9))
		(fn:older pet[]:all (see all) (if (> (len all) 1) (at all 1) (type:pet 0 "" (type:uint16[] 1 2 3))))`
	host := Host{"nil:see pet[] " + decl: func(a []Value) (int64, error) { seen = StructsOf[pet](a[0]); return 0, nil }}
	vm := instance(t, src, host, Limits{})
	pets := []pet{{Age: 3, NameLen: 5, Name: [8]byte{'a', 'b', 'c', 'd', 'e', 'X'}, Marks: [4]uint16{1, 2, 3, 77}}, {Age: 9}}
	if _, err := vm.CallWith("grow", Structs(pets[:1])); err != nil {
		t.Fatal(err)
	}
	want := pet{Age: 4, NameLen: 2, Name: [8]byte{'y', 'z'}, Marks: [4]uint16{1, 2, 9}}
	if pets[0] != want {
		t.Fatal(pets[0])
	}
	if n, err := vm.CallWith("older", Structs(pets)); n != 1 || err != nil || !slices.Equal(seen, pets) || StructsOf[pet](vm.Result())[0] != pets[1] {
		t.Fatal(n, err, seen, vm.Result())
	}
	_, err := vm.CallWith("grow", Structs(pets))
	wantKind(t, err, BadArgument, "argument 1 must be pet, but it is an array of 8")
	pets[1].Age = 256
	_, err = vm.CallWith("older", Structs(pets))
	wantKind(t, err, OutOfRange, "256")

	m, err := Compile(src)
	if err != nil {
		t.Fatal(err)
	}
	defer m.Close()
	if s := m.Exports()[0]; s.String() != "nil:grow pet "+decl || s.Params[0] != "pet" {
		t.Fatal(s)
	}
	_, err = m.New(Host{"nil:see pet[] (struct:pet uint8:age)": func([]Value) (int64, error) { return 0, nil }}, Limits{})
	wantKind(t, err, LinkError, "uint16[3]:marks")
	defer func() {
		if p, _ := recover().(string); !strings.Contains(p, "Small must be int64") {
			t.Fatal(p)
		}
	}()
	Structs([]struct{ Small int32 }{{1}})
}
