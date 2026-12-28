# Встраивание в C и C++

Нужны заголовок `crates/truevm-capi/include/truevm.h` и библиотека из `target/release`:
статическая `libtvm.a` или динамическая `libtvm.so`.

```sh
cargo build --release
cc -Icrates/truevm-capi/include examples/embed/main.c \
   target/release/libtvm.a -lpthread -ldl -lm -o price
./price
```

Полное описание каждой функции — в самом заголовке. Здесь — как они складываются вместе.

## Функция хоста

<!-- file: examples/embed/main.c -->
```c
/* The shop's side: one function the script may call. */
static int32_t stock(void *user, const int64_t *args, size_t nargs, int64_t *result) {
    const uint32_t *warehouse = user;
    (void)nargs; /* the VM has already checked the count and the types */
    if (args[0] >= 3) return 1; /* no such item: stop the script */
    *result = warehouse[args[0]];
    return 0;
}
```

`user` — ваш указатель, TrueVM только передаёт его обратно. Ноль значит успех, любое другое
число останавливает скрипт.

## Подготовка

<!-- file: examples/embed/main.c -->
```c
    /* 1. Source text to a module. */
    TvmStatus s = tvm_compile(src, len, &module, &err);
    free(src);
    if (s != TVM_OK) goto fail;

    /* 2. What the script may do, and how long it may run. */
    TvmHost *host = tvm_host_new();
    s = tvm_host_grant(host, "uint32:stock uint16:item", stock, warehouse, &err);
    if (s != TVM_OK) {
        tvm_host_free(host);
        goto fail;
    }
    TvmLimits limits = tvm_default_limits();
    limits.fuel = 10000;

    /* 3. An instance. It owns the host from here on. */
    s = tvm_instance_new(module, host, &limits, &vm, &err);
    if (s != TVM_OK) goto fail;
```

## Вызов

<!-- file: examples/embed/main.c -->
```c
    int64_t args[] = {base, item}, price;
    char *err;
    TvmStatus s = tvm_call(vm, "price", args, 2, &price, &err);
    if (s == TVM_OK) {
        printf("price(%" PRId64 ", %" PRId64 ") = %" PRId64 "\n", base, item, price);
    } else {
        printf("price(%" PRId64 ", %" PRId64 "): %s\n", base, item, err);
        tvm_string_free(err);
    }
```

## Кто чем владеет

| Что | Кто освобождает |
|---|---|
| `TvmModule` | вы, `tvm_module_free`; можно сразу после `tvm_instance_new` |
| `TvmHost` | `tvm_instance_new` забирает его всегда, даже при ошибке |
| `TvmInstance` | вы, `tvm_instance_free` |
| Текст ошибки и сигнатуры | вы, `tvm_string_free` |
| Байты из `tvm_module_save` | вы, `tvm_bytes_free` |
| `user` | вы, но не раньше экземпляра |

Функции `_free` принимают `NULL`. Вместо `char **err` тоже можно передать `NULL`, если текст
не нужен.

## Ограничения

- Функция хоста не должна бросать исключения C++ и делать `longjmp`: на пути лежат кадры
  TrueVM. Ловите исключения внутри и возвращайте ненулевой код.
- Из функции хоста нельзя вызвать тот же экземпляр: `tvm_call` вернёт `TVM_E_BUSY`.
- Разные экземпляры независимы, их можно запускать в разных потоках.
- При динамической линковке сравните `tvm_abi_version()` с `TVM_ABI_VERSION`.
