// Package truevm runs TrueLiSP scripts inside a Go program.
//
// A script can only call the functions its host grants, and only for as long as
// its fuel lasts. See the "Встраивание в Go" chapter of TrueLispBook.
//
// The package links target/release/libtvm.a: run `cargo build --release` in the
// repository root first.
package truevm

/*
#cgo CFLAGS: -I${SRCDIR}/../../crates/truevm-capi/include
#cgo LDFLAGS: ${SRCDIR}/../../target/release/libtvm.a
#cgo linux LDFLAGS: -ldl -lm -lpthread
#include <stdlib.h>
#include "trampoline.h"
*/
import "C"

import (
	"errors"
	"fmt"
	"reflect"
	"runtime"
	"runtime/cgo"
	"strconv"
	"strings"
	"unsafe"
)

// Kind classifies failures. Test for one with errors.Is(err, truevm.OutOfFuel).
type Kind int

const (
	BadArgument  Kind = C.TVM_E_ARGUMENT
	CompileError Kind = C.TVM_E_COMPILE // the message starts with line:column
	BadBytecode  Kind = C.TVM_E_BYTECODE
	LinkError    Kind = C.TVM_E_LINK // the script wants something that was not granted
	Busy         Kind = C.TVM_E_BUSY
	NoFunction   Kind = C.TVM_E_NO_FUNCTION
	WrongCount   Kind = C.TVM_E_ARG_COUNT

	// The script was stopped. The instance stays usable.
	OutOfFuel      Kind = C.TVM_TRAP_FUEL
	StackOverflow  Kind = C.TVM_TRAP_STACK
	DivideByZero   Kind = C.TVM_TRAP_DIVISION
	OutOfRange     Kind = C.TVM_TRAP_RANGE
	RequiresBroken Kind = C.TVM_TRAP_REQUIRES
	HostError      Kind = C.TVM_TRAP_HOST // unwraps to the error of the HostFunc
)

func (k Kind) Error() string { return fmt.Sprintf("truevm status %d", int(k)) }

// Error is what every failing function in this package returns.
type Error struct {
	Kind    Kind
	Message string
	Cause   error // set for HostError
}

func (e *Error) Error() string { return e.Message }

func (e *Error) Unwrap() []error {
	if e.Cause == nil {
		return []error{e.Kind}
	}
	return []error{e.Kind, e.Cause}
}

var errClosed = &Error{Kind: BadArgument, Message: "already closed"}

func failure(status C.TvmStatus, msg *C.char) error {
	if status == C.TVM_OK {
		return nil
	}
	return &Error{Kind: Kind(status), Message: takeString(msg)}
}

func takeString(s *C.char) string {
	defer C.tvm_string_free(s)
	return C.GoString(s)
}

// Signature describes a function the way scripts write it: uint8:health int16.
type Signature struct {
	Name    string
	Params  []string
	Result  string
	Structs []string // declarations of the structs that the types name
}

func (s Signature) String() string {
	words := append([]string{s.Result + ":" + s.Name}, s.Params...)
	return strings.Join(append(words, s.Structs...), " ")
}

func declarations(text string) []string {
	var out []string
	for _, d := range strings.Split(text, "(struct:") {
		if d = strings.TrimSpace(d); d != "" {
			out = append(out, "(struct:"+d)
		}
	}
	return out
}

// Module is compiled code. It cannot change, so any number of instances can be
// made from it. Close it when it is no longer needed; instances live on.
type Module struct{ ptr *C.TvmModule }

// Compile turns source text into a module, proving its contracts on the way.
func Compile(src string) (*Module, error) {
	var m Module
	var msg *C.char
	s := C.tvm_compile((*C.char)(unsafe.Pointer(unsafe.StringData(src))), C.size_t(len(src)), &m.ptr, &msg)
	if err := failure(s, msg); err != nil {
		return nil, err
	}
	return &m, nil
}

// Load reads bytecode made by Bytecode or `tvm build`. It is verified, so it
// may come from an untrusted source.
func Load(bytecode []byte) (*Module, error) {
	var m Module
	var msg *C.char
	s := C.tvm_module_load((*C.uint8_t)(unsafe.SliceData(bytecode)), C.size_t(len(bytecode)), &m.ptr, &msg)
	if err := failure(s, msg); err != nil {
		return nil, err
	}
	return &m, nil
}

// Bytecode returns the module in the format of .tvm files.
func (m *Module) Bytecode() []byte {
	var n C.size_t
	p := C.tvm_module_save(m.ptr, &n)
	defer C.tvm_bytes_free(p, n)
	return C.GoBytes(unsafe.Pointer(p), C.int(n))
}

// Exports lists the functions the host can call.
func (m *Module) Exports() []Signature {
	return signatures(func(i C.size_t) *C.char { return C.tvm_module_export(m.ptr, i) })
}

// Imports lists the functions the script wants from the host: its permissions.
func (m *Module) Imports() []Signature {
	return signatures(func(i C.size_t) *C.char { return C.tvm_module_import(m.ptr, i) })
}

func signatures(get func(C.size_t) *C.char) []Signature {
	var out []Signature
	for i := C.size_t(0); ; i++ {
		p := get(i)
		if p == nil {
			return out
		}
		// The declarations of structs stand at the end and contain spaces.
		text, structs, _ := strings.Cut(takeString(p), "(struct:")
		words := strings.Fields(text)
		colon := strings.LastIndexByte(words[0], ':')
		out = append(out, Signature{Name: words[0][colon+1:], Params: words[1:], Result: words[0][:colon], Structs: declarations(structs)})
	}
}

// Close releases the module. Closing twice is harmless.
func (m *Module) Close() {
	C.tvm_module_free(m.ptr)
	m.ptr = nil
}

// HostFunc is a function granted to a script. The count and types of args have
// been checked; bools are 0 and 1. The result is checked too. args is valid only
// until the function returns. An error stops the script.
type HostFunc func(args []int64) (int64, error)

// HostFuncWith is a HostFunc for functions that take arrays or text.
type HostFuncWith func(args []Value) (int64, error)

// Host maps signatures, written as in the script's extern, to functions. Each is
// a HostFunc or, if it takes arrays or text, a HostFuncWith:
//
//	truevm.Host{
//		"nil:beep uint16:hertz": func(args []int64) (int64, error) { .. },
//		"nil:show str:text":     func(args []truevm.Value) (int64, error) { .. },
//	}
type Host map[string]any

// Value is what a script gives to the host: a number, a bool as 0 or 1, or an
// array. It is a copy, so the host may keep it.
type Value struct {
	number int64
	kind   C.int32_t
	bytes  []byte // the elements as they lie in memory
}

func newValue(a *C.TvmArg) Value {
	v := Value{number: int64(a.number), kind: a.kind}
	if a.kind != C.TVM_NUMBER {
		v.bytes = C.GoBytes(a.data, C.int(int(a.len)*v.size()))
	}
	return v
}

// size is how many bytes one element takes.
func (v Value) size() int {
	switch v.kind {
	case C.TVM_BOOL_ARRAY, C.TVM_INT8_ARRAY, C.TVM_UINT8_ARRAY:
		return 1
	case C.TVM_INT16_ARRAY, C.TVM_UINT16_ARRAY:
		return 2
	case C.TVM_INT32_ARRAY, C.TVM_UINT32_ARRAY:
		return 4
	}
	return 8
}

// Int is the number; 0 for an array.
func (v Value) Int() int64 { return v.number }

// Len is the number of elements in the array; 0 for a number.
func (v Value) Len() int { return len(v.bytes) / v.size() }

// Ints returns the elements of the array.
func (v Value) Ints() []int64 {
	out := make([]int64, v.Len())
	for i := range out {
		p := unsafe.Pointer(&v.bytes[i*v.size()])
		switch v.kind {
		case C.TVM_BOOL_ARRAY, C.TVM_UINT8_ARRAY:
			out[i] = int64(*(*uint8)(p))
		case C.TVM_INT8_ARRAY:
			out[i] = int64(*(*int8)(p))
		case C.TVM_INT16_ARRAY:
			out[i] = int64(*(*int16)(p))
		case C.TVM_UINT16_ARRAY:
			out[i] = int64(*(*uint16)(p))
		case C.TVM_INT32_ARRAY:
			out[i] = int64(*(*int32)(p))
		case C.TVM_UINT32_ARRAY:
			out[i] = int64(*(*uint32)(p))
		default:
			out[i] = *(*int64)(p)
		}
	}
	return out
}

// String is the text in a str or uint8[], with bytes that are not UTF-8 left as
// they are. Other values are formatted as numbers.
func (v Value) String() string {
	switch v.kind {
	case C.TVM_UINT8_ARRAY:
		return string(v.bytes)
	case C.TVM_NUMBER:
		return strconv.FormatInt(v.number, 10)
	}
	return fmt.Sprint(v.Ints())
}

// Limits bounds one Call. Zero fields mean the default.
type Limits struct {
	Fuel  uint64 // upper bound on instructions, 100 million by default
	Stack int    // 8-byte slots for variables and arrays, 16384 by default
	Depth int    // nested calls, 1024 by default
}

// Instance is a module linked with a host. Use it from one goroutine at a time.
type Instance struct {
	ptr     *C.TvmInstance
	handles []cgo.Handle
	call    callState
}

// callState carries what cannot pass through C from a HostFunc to Call.
type callState struct {
	err      error
	panicked any
}

type binding struct {
	fn   HostFunc
	with HostFuncWith // instead of fn
	call *callState
}

func bind(fn any, call *callState) (b binding, ok bool) {
	b.call = call
	switch fn := fn.(type) {
	case HostFunc:
		b.fn = fn
	case func([]int64) (int64, error):
		b.fn = fn
	case HostFuncWith:
		b.with = fn
	case func([]Value) (int64, error):
		b.with = fn
	}
	return b, b.fn != nil || b.with != nil
}

// New links the module with what the host grants. Close the instance when done.
func (m *Module) New(host Host, limits Limits) (*Instance, error) {
	if m.ptr == nil {
		return nil, errClosed
	}
	vm := &Instance{}
	h := C.tvm_host_new()
	for sig, fn := range host {
		b, ok := bind(fn, &vm.call)
		if !ok {
			C.tvm_host_free(h)
			vm.Close()
			return nil, &Error{Kind: BadArgument, Message: fmt.Sprintf("%s: want a HostFunc or a HostFuncWith, got %T", sig, fn)}
		}
		handle := cgo.NewHandle(b)
		vm.handles = append(vm.handles, handle)
		text := C.CString(sig)
		var msg *C.char
		s := C.grant(h, text, C.uintptr_t(handle), C.bool(b.with != nil), &msg)
		C.free(unsafe.Pointer(text))
		if err := failure(s, msg); err != nil {
			C.tvm_host_free(h)
			vm.Close()
			return nil, err
		}
	}
	l := C.tvm_default_limits()
	if limits.Fuel != 0 {
		l.fuel = C.uint64_t(limits.Fuel)
	}
	if limits.Stack != 0 {
		l.stack = C.size_t(limits.Stack)
	}
	if limits.Depth != 0 {
		l.depth = C.size_t(limits.Depth)
	}
	var msg *C.char
	s := C.tvm_instance_new(m.ptr, h, &l, &vm.ptr, &msg) // takes h
	if err := failure(s, msg); err != nil {
		vm.Close()
		return nil, err
	}
	return vm, nil
}

// Call runs a function of the script. Bools are 0 and 1, nil gives 0, an array
// gives its length, see Result.
func (vm *Instance) Call(name string, args ...int64) (int64, error) {
	if vm.ptr == nil {
		return 0, errClosed
	}
	text := C.CString(name)
	defer C.free(unsafe.Pointer(text))
	var result C.int64_t
	var msg *C.char
	s := C.tvm_call(vm.ptr, text, (*C.int64_t)(unsafe.Pointer(unsafe.SliceData(args))), C.size_t(len(args)), &result, &msg)
	return int64(result), vm.outcome(s, msg)
}

// Arg is an argument of CallWith, made by Int, Array or Text.
type Arg struct {
	kind   C.int32_t
	number int64
	data   unsafe.Pointer
	len    int
}

// Int is a number, or a bool given as 0 or 1.
func Int(v int64) Arg { return Arg{number: v} }

// Element is what a slice given to a script may hold.
type Element interface {
	~bool | ~int8 | ~uint8 | ~int16 | ~uint16 | ~int32 | ~uint32 | ~int64 | ~int
}

// Array lends a slice to the script for one call. The script works on a copy. If
// the call succeeds, its changes are written back to s; after any error s is
// exactly as it was. A slice the script does not change is not written to.
func Array[T Element](s []T) Arg {
	a := Arg{len: len(s)}
	if len(s) > 0 {
		a.data = unsafe.Pointer(unsafe.SliceData(s))
	}
	switch reflect.TypeFor[T]().Kind() {
	case reflect.Bool:
		a.kind = C.TVM_BOOL_ARRAY
	case reflect.Int8:
		a.kind = C.TVM_INT8_ARRAY
	case reflect.Uint8:
		a.kind = C.TVM_UINT8_ARRAY
	case reflect.Int16:
		a.kind = C.TVM_INT16_ARRAY
	case reflect.Uint16:
		a.kind = C.TVM_UINT16_ARRAY
	case reflect.Int32:
		a.kind = C.TVM_INT32_ARRAY
	case reflect.Uint32:
		a.kind = C.TVM_UINT32_ARRAY
	case reflect.Int64:
		a.kind = C.TVM_INT64_ARRAY
	case reflect.Int:
		a.kind = C.TVM_INT64_ARRAY
		if strconv.IntSize == 32 {
			a.kind = C.TVM_INT32_ARRAY
		}
	}
	return a
}

// slots says how many int64 a Go struct takes, or panics if it cannot mirror a
// struct of a script: all of its fields must be int64 or arrays that fill whole
// 8-byte slots.
func slots[T any]() int {
	t := reflect.TypeFor[T]()
	if t.Kind() != reflect.Struct || t.Size() == 0 {
		panic(fmt.Sprintf("truevm: %v is not a struct with fields", t))
	}
	for i := 0; i < t.NumField(); i++ {
		f := t.Field(i).Type
		number := f.Kind() == reflect.Int64
		array := f.Kind() == reflect.Array && f.Size()%8 == 0
		if array {
			switch f.Elem().Kind() {
			case reflect.Bool, reflect.Int8, reflect.Uint8, reflect.Int16, reflect.Uint16, reflect.Int32, reflect.Uint32, reflect.Int64:
			default:
				array = false
			}
		}
		if !number && !array {
			panic(fmt.Sprintf("truevm: %v.%s must be int64, or an array of numbers that takes a multiple of 8 bytes", t, t.Field(i).Name))
		}
	}
	return int(t.Size() / 8)
}

// Structs lends structs to the script for one call, like Array. For a parameter
// that takes a single struct pass one element. T mirrors the struct of the script
// field by field: int64 for a number or a bool; for str[..n] an int64 with the
// length and then a [n]byte, with n rounded up to 8.
func Structs[T any](s []T) Arg {
	a := Arg{kind: C.TVM_INT64_ARRAY, len: len(s) * slots[T]()}
	if len(s) > 0 {
		a.data = unsafe.Pointer(unsafe.SliceData(s))
	}
	return a
}

// StructsOf returns the structs in a value that a script has given to the host or
// returned.
func StructsOf[T any](v Value) []T {
	n := slots[T]()
	if v.kind != C.TVM_INT64_ARRAY || len(v.bytes)%(n*8) != 0 {
		return nil
	}
	out := make([]T, len(v.bytes)/(n*8))
	if len(out) > 0 {
		copy(unsafe.Slice((*byte)(unsafe.Pointer(&out[0])), len(v.bytes)), v.bytes)
	}
	return out
}

// Text passes a copy of s to a parameter that takes str or uint8[].
func Text(s string) Arg { return Array([]byte(s)) }

// CallWith is Call for functions that take arrays:
//
//	vm.CallWith("tick", truevm.Int(frame), truevm.Array(screen))
func (vm *Instance) CallWith(name string, args ...Arg) (int64, error) {
	if vm.ptr == nil {
		return 0, errClosed
	}
	text := C.CString(name)
	defer C.free(unsafe.Pointer(text))
	var pinned runtime.Pinner
	defer pinned.Unpin()
	list := make([]C.TvmArg, len(args))
	for i, a := range args {
		if a.data != nil {
			pinned.Pin(a.data)
		}
		list[i] = C.TvmArg{kind: a.kind, number: C.int64_t(a.number), data: a.data, len: C.size_t(a.len)}
	}
	var result C.int64_t
	var msg *C.char
	s := C.tvm_call_with(vm.ptr, text, unsafe.SliceData(list), C.size_t(len(list)), &result, &msg)
	return int64(result), vm.outcome(s, msg)
}

// Result is the array that the last Call or CallWith returned. It is empty if that
// returned anything else or failed.
func (vm *Instance) Result() Value {
	var a C.TvmArg
	C.tvm_result(vm.ptr, &a)
	return newValue(&a)
}

// outcome turns the status of a call into an error, adding what the HostFunc
// left for it.
func (vm *Instance) outcome(s C.TvmStatus, msg *C.char) error {
	err := failure(s, msg)
	if s == C.TVM_TRAP_HOST {
		call := vm.call
		vm.call = callState{}
		if call.panicked != nil {
			panic(call.panicked)
		}
		if e := (*Error)(nil); errors.As(err, &e) {
			e.Cause = call.err
			e.Message = "host error: " + call.err.Error()
		}
	}
	return err
}

// FuelUsed reports what the last Call spent.
func (vm *Instance) FuelUsed() uint64 { return uint64(C.tvm_fuel_used(vm.ptr)) }

// Close releases the instance. Closing twice is harmless; closing from a
// HostFunc of the same instance is not allowed.
func (vm *Instance) Close() {
	C.tvm_instance_free(vm.ptr)
	vm.ptr = nil
	for _, h := range vm.handles {
		h.Delete()
	}
	vm.handles = nil
}

//export truevmCallHost
func truevmCallHost(handle C.uintptr_t, args *C.int64_t, nargs C.size_t, result *C.int64_t) C.int32_t {
	b := cgo.Handle(handle).Value().(binding)
	return b.run(result, func() (int64, error) {
		return b.fn(unsafe.Slice((*int64)(unsafe.Pointer(args)), nargs))
	})
}

//export truevmCallHostWith
func truevmCallHostWith(handle C.uintptr_t, args *C.TvmArg, nargs C.size_t, result *C.int64_t) C.int32_t {
	b := cgo.Handle(handle).Value().(binding)
	return b.run(result, func() (int64, error) {
		list := unsafe.Slice(args, nargs)
		values := make([]Value, len(list))
		for i := range list {
			values[i] = newValue(&list[i])
		}
		return b.with(values)
	})
}

func (b binding) run(result *C.int64_t, fn func() (int64, error)) (status C.int32_t) {
	// A panic must not unwind through the VM's frames. Call raises it again.
	defer func() {
		if p := recover(); p != nil {
			b.call.panicked = p
			status = 1
		}
	}()
	v, err := fn()
	if err != nil {
		b.call.err = err
		return 1
	}
	*result = C.int64_t(v)
	return 0
}
