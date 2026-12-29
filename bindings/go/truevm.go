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
	Name   string
	Params []string
	Result string
}

func (s Signature) String() string {
	return strings.Join(append([]string{s.Result + ":" + s.Name}, s.Params...), " ")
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
		words := strings.Fields(takeString(p))
		colon := strings.LastIndexByte(words[0], ':')
		out = append(out, Signature{Name: words[0][colon+1:], Params: words[1:], Result: words[0][:colon]})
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

// Host maps signatures, written as in the script's extern, to functions.
type Host map[string]HostFunc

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
	call *callState
}

// New links the module with what the host grants. Close the instance when done.
func (m *Module) New(host Host, limits Limits) (*Instance, error) {
	if m.ptr == nil {
		return nil, errClosed
	}
	vm := &Instance{}
	h := C.tvm_host_new()
	for sig, fn := range host {
		handle := cgo.NewHandle(binding{fn, &vm.call})
		vm.handles = append(vm.handles, handle)
		text := C.CString(sig)
		var msg *C.char
		s := C.grant(h, text, C.uintptr_t(handle), &msg)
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

// Call runs a function of the script. Bools are 0 and 1, nil gives 0.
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

// Arg is an argument of CallWith, made by Int or Array.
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
func truevmCallHost(handle C.uintptr_t, args *C.int64_t, nargs C.size_t, result *C.int64_t) (status C.int32_t) {
	b := cgo.Handle(handle).Value().(binding)
	// A panic must not unwind through the VM's frames. Call raises it again.
	defer func() {
		if p := recover(); p != nil {
			b.call.panicked = p
			status = 1
		}
	}()
	v, err := b.fn(unsafe.Slice((*int64)(unsafe.Pointer(args)), nargs))
	if err != nil {
		b.call.err = err
		return 1
	}
	*result = C.int64_t(v)
	return 0
}
