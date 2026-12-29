"""Text to and from a script, through ctypes."""
import ctypes as c

NUMBER, UINT8_ARRAY = 0, 3


class Arg(c.Structure):
    _fields_ = [("kind", c.c_int32), ("number", c.c_int64), ("data", c.c_void_p), ("len", c.c_size_t)]


HOST_FN_WITH = c.CFUNCTYPE(c.c_int32, c.c_void_p, c.POINTER(Arg), c.c_size_t, c.POINTER(c.c_int64))

lib = c.CDLL("target/release/libtvm.so")
lib.tvm_host_new.restype = c.c_void_p
lib.tvm_compile.argtypes = [c.c_char_p, c.c_size_t, c.c_void_p, c.c_void_p]
lib.tvm_host_grant_with.argtypes = [c.c_void_p, c.c_char_p, HOST_FN_WITH, c.c_void_p, c.c_void_p]
lib.tvm_instance_new.argtypes = [c.c_void_p] * 5
lib.tvm_call_with.argtypes = [c.c_void_p, c.c_char_p, c.POINTER(Arg), c.c_size_t, c.c_void_p, c.c_void_p]
lib.tvm_result.argtypes, lib.tvm_result.restype = [c.c_void_p, c.POINTER(Arg)], None
for free in (lib.tvm_string_free, lib.tvm_module_free, lib.tvm_instance_free):
    free.argtypes, free.restype = [c.c_void_p], None


def check(status, err):
    if status != 0:
        message = c.string_at(err.value).decode()
        lib.tvm_string_free(err)
        raise RuntimeError(message)


def text(arg):
    return c.string_at(arg.data, arg.len).decode(errors="replace")


@HOST_FN_WITH
def show(user, args, nargs, result):
    print(text(args[0]))
    return 0


def call(name, *args):
    """Numbers and strings in; the text that the function returned out."""
    data = [a.encode() if isinstance(a, str) else a for a in args]
    buffers = [c.create_string_buffer(a, len(a)) if isinstance(a, bytes) else None for a in data]
    list_ = (Arg * len(args))(*[
        Arg(kind=UINT8_ARRAY, data=c.addressof(b), len=len(a)) if b is not None else Arg(kind=NUMBER, number=a)
        for a, b in zip(data, buffers)
    ])
    check(lib.tvm_call_with(vm, name, list_, len(args), None, c.byref(err)), err)
    result = Arg()
    lib.tvm_result(vm, result)
    return text(result)


with open("examples/embed/message.tl", "rb") as f:
    src = f.read()
module, vm, err = c.c_void_p(), c.c_void_p(), c.c_void_p()
check(lib.tvm_compile(src, len(src), c.byref(module), c.byref(err)), err)
host = lib.tvm_host_new()
check(lib.tvm_host_grant_with(host, b"nil:show str:text", show, None, c.byref(err)), err)
check(lib.tvm_instance_new(module, host, None, c.byref(vm), c.byref(err)), err)
lib.tvm_module_free(module)

call(b"found", "Лиса", 1, 250)
print(call(b"item-name", 7))
lib.tvm_instance_free(vm)
