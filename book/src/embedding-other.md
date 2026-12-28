# Другие языки и отдельный процесс

## Через динамическую библиотеку

Любой язык, который умеет вызывать функции C, может загрузить `libtvm.so`. Вот Python с модулем
`ctypes`, без установки пакетов. Сначала описываем функции:

<!-- file: examples/embed/main.py -->
```python
HOST_FN = c.CFUNCTYPE(c.c_int32, c.c_void_p, c.POINTER(c.c_int64), c.c_size_t, c.POINTER(c.c_int64))

lib = c.CDLL("target/release/libtvm.so")
lib.tvm_host_new.restype = c.c_void_p
lib.tvm_compile.argtypes = [c.c_char_p, c.c_size_t, c.c_void_p, c.c_void_p]
```

Затем функция хоста и экземпляр:

<!-- file: examples/embed/main.py -->
```python
@HOST_FN
def stock(user, args, nargs, result):
    if args[0] >= len(warehouse):
        return 1
    result[0] = warehouse[args[0]]
    return 0
```

<!-- file: examples/embed/main.py -->
```python
host = lib.tvm_host_new()
check(lib.tvm_host_grant(host, b"uint32:stock uint16:item", stock, None, c.byref(err)), err)
check(lib.tvm_instance_new(module, host, None, c.byref(vm), c.byref(err)), err)
lib.tvm_module_free(module)
```

Пример целиком — в `examples/embed/main.py`. Запускать его нужно из корня репозитория.

На что смотреть в своём языке:

- **Объект обратного вызова должен жить** не меньше экземпляра. В Python это значит — хранить
  ссылку на `stock`: сборщик мусора не знает, что функция нужна TrueVM.
- **Исключения** не должны выходить из обратного вызова. Превращайте их в ненулевой код.
- **`size_t` и `int64_t`** — разные типы на 32-битных системах. Описывайте их точно.

## Отдельный процесс

Если скрипт просто что-то считает, хватит программы `tvm`:

```console
$ tvm run examples/contracts.tl withdraw 100 30
70 : uint32
$ tvm run examples/contracts.tl withdraw 30 100
trap: arguments break the requires of withdraw
$ tvm --fuel 1000 '(while true 1)'
trap: out of fuel
```

Результат печатается в стандартный вывод, ошибки — в поток ошибок, а код выхода при ошибке
равен 1. Своих функций такой скрипт получить не может: доступен только `print`. Зато сбой точно
не заденет вашу программу.

Удобно и в CI: `tvm check мод.tl` проверит скрипт и его контракты, ничего не запуская.
