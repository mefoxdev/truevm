"""The shop example through ctypes: any language with a C FFI works like this."""
import ctypes as c
import sys

HOST_FN = c.CFUNCTYPE(c.c_int32, c.c_void_p, c.POINTER(c.c_int64), c.c_size_t, c.POINTER(c.c_int64))

lib = c.CDLL("target/release/libtvm.so")
lib.tvm_host_new.restype = c.c_void_p
lib.tvm_compile.argtypes = [c.c_char_p, c.c_size_t, c.c_void_p, c.c_void_p]
lib.tvm_host_grant.argtypes = [c.c_void_p, c.c_char_p, HOST_FN, c.c_void_p, c.c_void_p]
lib.tvm_instance_new.argtypes = [c.c_void_p, c.c_void_p, c.c_void_p, c.c_void_p, c.c_void_p]
lib.tvm_call.argtypes = [c.c_void_p, c.c_char_p, c.c_void_p, c.c_size_t, c.c_void_p, c.c_void_p]
for free in (lib.tvm_string_free, lib.tvm_module_free, lib.tvm_instance_free):
    free.argtypes, free.restype = [c.c_void_p], None


def check(status, err):
    if status != 0:
        message = c.string_at(err.value).decode()
        lib.tvm_string_free(err)
        raise RuntimeError(message)


warehouse = [5, 500, 100]


@HOST_FN
def stock(user, args, nargs, result):
    if args[0] >= len(warehouse):
        return 1
    result[0] = warehouse[args[0]]
    return 0


with open(sys.argv[1] if len(sys.argv) > 1 else "examples/embed/price.tl", "rb") as f:
    src = f.read()
module, vm, err = c.c_void_p(), c.c_void_p(), c.c_void_p()
check(lib.tvm_compile(src, len(src), c.byref(module), c.byref(err)), err)
host = lib.tvm_host_new()
check(lib.tvm_host_grant(host, b"uint32:stock uint16:item", stock, None, c.byref(err)), err)
check(lib.tvm_instance_new(module, host, None, c.byref(vm), c.byref(err)), err)
lib.tvm_module_free(module)

for base, item in [(200, 0), (200, 1), (0, 1), (200, 9)]:
    args, price = (c.c_int64 * 2)(base, item), c.c_int64()
    try:
        check(lib.tvm_call(vm, b"price", args, 2, c.byref(price), c.byref(err)), err)
        print(f"price({base}, {item}) = {price.value}")
    except RuntimeError as e:
        print(f"price({base}, {item}): {e}")
lib.tvm_instance_free(vm)
