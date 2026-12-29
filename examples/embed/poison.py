"""An array lent to a script, through ctypes."""
import ctypes as c

UINT8_ARRAY = 3


class Arg(c.Structure):
    _fields_ = [("kind", c.c_int32), ("number", c.c_int64), ("data", c.c_void_p), ("len", c.c_size_t)]


lib = c.CDLL("target/release/libtvm.so")
lib.tvm_compile.argtypes = [c.c_char_p, c.c_size_t, c.c_void_p, c.c_void_p]
lib.tvm_instance_new.argtypes = [c.c_void_p] * 5
lib.tvm_call_with.argtypes = [c.c_void_p, c.c_char_p, c.POINTER(Arg), c.c_size_t, c.c_void_p, c.c_void_p]
for free in (lib.tvm_string_free, lib.tvm_module_free, lib.tvm_instance_free):
    free.argtypes, free.restype = [c.c_void_p], None


def check(status, err):
    if status != 0:
        message = c.string_at(err.value).decode()
        lib.tvm_string_free(err)
        raise RuntimeError(message)


with open("examples/embed/poison.tl", "rb") as f:
    src = f.read()
module, vm, err = c.c_void_p(), c.c_void_p(), c.c_void_p()
check(lib.tvm_compile(src, len(src), c.byref(module), c.byref(err)), err)
check(lib.tvm_instance_new(module, None, None, c.byref(vm), c.byref(err)), err)
lib.tvm_module_free(module)


def poison(hp, dose):
    """hp is a bytearray; the script changes it in place."""
    data = (c.c_uint8 * len(hp)).from_buffer(hp)
    args = (Arg * 2)(Arg(kind=UINT8_ARRAY, data=c.addressof(data), len=len(hp)), Arg(number=dose))
    alive = c.c_int64()
    check(lib.tvm_call_with(vm, b"poison", args, 2, c.byref(alive), c.byref(err)), err)
    return alive.value


hp = bytearray([100, 30, 55, 8])
for change in (None, None, 101):
    if change is not None:
        hp[2] = change  # the script was promised 0..100
    try:
        print(f"alive: {poison(hp, 30)}, hp:", *hp)
    except RuntimeError as e:
        print(f"{e}, hp:", *hp)
lib.tvm_instance_free(vm)
