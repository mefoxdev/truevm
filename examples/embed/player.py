"""A struct lent to a script, through ctypes."""
import ctypes as c

NUMBER, UINT8_ARRAY, INT64_ARRAY = 0, 3, 8


class Arg(c.Structure):
    _fields_ = [("kind", c.c_int32), ("number", c.c_int64), ("data", c.c_void_p), ("len", c.c_size_t)]


class Player(c.Structure):
    """(struct:player str[..16]:name int[0..100]:hp uint16:coins)"""

    _fields_ = [("name_len", c.c_int64), ("name_bytes", c.c_char * 16), ("hp", c.c_int64), ("coins", c.c_int64)]

    def __init__(self, name, hp, coins):
        super().__init__(len(name.encode()), name.encode(), hp, coins)

    def __str__(self):
        return f"{self.name_bytes[:self.name_len].decode()} hp={self.hp} coins={self.coins}"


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


@HOST_FN_WITH
def save(user, args, nargs, result):
    print("save", c.cast(args[0].data, c.POINTER(Player))[0])
    return 0


def players(data):
    """One Player or an array of them; the script changes it in place."""
    return Arg(kind=INT64_ARRAY, data=c.addressof(data), len=c.sizeof(data) // 8)


def call(name, *args):
    check(lib.tvm_call_with(vm, name, (Arg * len(args))(*args), len(args), None, c.byref(err)), err)


with open("examples/embed/player.tl", "rb") as f:
    src = f.read()
module, vm, err = c.c_void_p(), c.c_void_p(), c.c_void_p()
check(lib.tvm_compile(src, len(src), c.byref(module), c.byref(err)), err)
host = lib.tvm_host_new()
check(lib.tvm_host_grant_with(host, b"nil:save player:p " + Player.__doc__.encode(), save, None, c.byref(err)), err)
check(lib.tvm_instance_new(module, host, None, c.byref(vm), c.byref(err)), err)
lib.tvm_module_free(module)

team = (Player * 3)(Player("Лис", 50, 7), Player("Ёж", 80, 30), Player("Сова", 10, 5))
for _ in range(2):
    call(b"hit", players(team[0]), Arg(kind=NUMBER, number=30))
print("now", team[0])
call(b"richest", players(team))
name = Arg()
lib.tvm_result(vm, name)
print("richest:", c.string_at(name.data, name.len).decode())
team[0].hp = 101  # the type says 0..100
try:
    call(b"richest", players(team))
except RuntimeError as e:
    print(e)
lib.tvm_instance_free(vm)
