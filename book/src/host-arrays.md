# Массивы и текст между хостом и скриптом

Хост может отдать скрипту целый массив: картинку, карту уровня, здоровье всех персонажей. Скрипт
меняет его, а хост после вызова видит результат. Это один переход через границу вместо тысяч.

<!-- file: examples/embed/poison.tl -->
```lisp
; Poison hits everyone on the level. Returns how many are still alive.
(fn:poison int[0..100][]:hp uint8:dose
  (ensures (<= result (len hp)))
  (let (uint24:alive 0)
    (for i 0 (len hp)
      (invariant (<= alive i))
      (let (left (clamp:int[0..100] (- (at hp i) dose)))
        (set (at hp i) left)
        (if (> left 0) (set alive (+ alive 1)))))
    alive))
```

В самом языке для этого ничего нового нет: это обычная функция с [массивом](arrays.md) в
параметре. Длину можно указать точно, `uint24[1536]:screen`, или оставить любой, `uint8[]:hp`.

## Как передать

Нужна отдельная функция вызова: `CallWith` в Go, `call_with` в Rust, `tvm_call_with` в C.
Элементы у хоста могут быть любого обычного типа, от `bool` и 8-битных чисел до `int64`. Совпадать
с типом в скрипте он не обязан: важно, чтобы помещались сами значения.

**Go**

<!-- file: bindings/go/examples/poison/main.go -->
```go
		alive, err := vm.CallWith("poison", truevm.Array(hp), truevm.Int(dose))
		if err != nil {
			fmt.Print(err) // hp is as it was before the call
		} else {
			fmt.Print("alive: ", alive)
		}
```

**Rust**

<!-- file: crates/truelisp/examples/poison.rs -->
```rust
        match vm.call_with("poison", [(&mut hp).into(), 30.into()]) {
            Ok(alive) => print!("alive: {alive}, hp:"),
            Err(trap) => print!("{trap}, hp:"), // hp is as it was before the call
        }
```

Если элементы лежат в памяти не подряд, реализуйте для своего типа `HostArray`.

**C**

<!-- file: examples/embed/poison.c -->
```c
    TvmArg args[] = {
        {.kind = TVM_UINT8_ARRAY, .data = hp, .len = n},
        {.kind = TVM_NUMBER, .number = dose},
    };
    int64_t alive;
    char *err;
    if (tvm_call_with(vm, "poison", args, 2, &alive, &err) == TVM_OK) {
```

**Python** и другие языки с FFI

<!-- file: examples/embed/poison.py -->
```python
    data = (c.c_uint8 * len(hp)).from_buffer(hp)
    args = (Arg * 2)(Arg(kind=UINT8_ARRAY, data=c.addressof(data), len=len(hp)), Arg(number=dose))
    alive = c.c_int64()
    check(lib.tvm_call_with(vm, b"poison", args, 2, c.byref(alive), c.byref(err)), err)
```

Все четыре программы лежат рядом с примером про магазин и печатают одно и то же:

```text
alive: 2, hp: 70 0 25 0
alive: 1, hp: 40 0 0 0
value 101 is out of range, hp: 40 0 101 0
```

В третий раз в массиве оказалось число 101, а скрипту обещали `int[0..100]`. Вызов не состоялся.

## Текст

Строка для скрипта — массив байтов, для неё есть короткая запись: `truevm.Text("Лиса")` в Go. Обратно
текст идёт двумя путями: скрипт вызывает функцию хоста или возвращает строку.

<!-- file: examples/embed/message.tl -->
```lisp
; Text goes both ways: the script shows messages and gives names back.
(extern nil:show str:text)

(fn:item-name uint8:item
  (if (= item 0) "меч"
    (if (= item 1) "щит" (type:str "предмет №" item))))

(fn:found str:player uint8:item uint16:coins
  (show (type:str player " находит " (item-name item) " и монеты: " coins)))
```

**Go.** Функция хоста, которой нужен массив или текст, принимает `[]truevm.Value`:

<!-- file: bindings/go/examples/message/main.go -->
```go
	host := truevm.Host{
		"nil:show str:text": func(args []truevm.Value) (int64, error) {
			fmt.Println(args[0])
			return 0, nil
		},
	}
```

Возвращённый массив лежит в `Result`, а сам вызов даёт его длину:

<!-- file: bindings/go/examples/message/main.go -->
```go
	// Text for the script.
	if _, err := vm.CallWith("found", truevm.Text("Лиса"), truevm.Int(1), truevm.Int(250)); err != nil {
		log.Fatal(err)
	}
	// Text from the script.
	if _, err := vm.Call("item-name", 7); err != nil {
		log.Fatal(err)
	}
	fmt.Println(vm.Result())
```

**Rust.** `grant_with` вместо `grant`:

<!-- file: crates/truelisp/examples/message.rs -->
```rust
    let host = Host::new().grant_with("nil:show str:text", |args| {
        if let [Value::Array(text)] = args {
            println!("{}", text.text());
        }
        Ok(0)
    })?;
```

<!-- file: crates/truelisp/examples/message.rs -->
```rust
    // Text from the script.
    vm.call("item-name", &[7]).map_err(|t| t.to_string())?;
    println!("{}", vm.result().text());
```

**C.** `tvm_host_grant_with` и `tvm_result`. Нуля в конце текста нет, поэтому печатайте с длиной:

<!-- file: examples/embed/message.c -->
```c
/* The game's side: shows one line. The text does not end in NUL. */
static int32_t show(void *user, const TvmArg *args, size_t nargs, int64_t *result) {
    (void)user, (void)nargs, (void)result;
    printf("%.*s\n", (int)args[0].len, (const char *)args[0].data);
    return 0;
}
```

<!-- file: examples/embed/message.c -->
```c
    /* Text from the script. */
    int64_t item = 7;
    if (tvm_call(vm, "item-name", &item, 1, NULL, &err) != TVM_OK) goto fail;
    TvmArg name;
    tvm_result(vm, &name);
    printf("%.*s\n", (int)name.len, (const char *)name.data);
```

**Python**

<!-- file: examples/embed/message.py -->
```python
def text(arg):
    return c.string_at(arg.data, arg.len).decode(errors="replace")


@HOST_FN_WITH
def show(user, args, nargs, result):
    print(text(args[0]))
    return 0
```

Функция хоста получает копию, уже проверенную по типу из `extern`. В C и Rust она живёт до выхода из
этой функции, а результат вызова — до следующего вызова. В Go `Value` можно хранить сколько угодно.

Скрипт не обязан присылать правильный UTF-8. Go и C отдают байты как есть, `text()` в Rust ставит `�`
на место испорченных.

## Структуры

[Структура](structs.md) передаётся так же, как массив: скрипт работает с копией, а при любой остановке у
хоста ничего не меняется. На границе она выглядит как обычная структура C:

<!-- file: examples/embed/player.c -->
```c
/* (struct:player str[..16]:name int[0..100]:hp uint16:coins)
 * Every number is an int64_t. A text is its length and room for the longest one,
 * rounded up to 8 bytes. */
typedef struct Player {
    int64_t name_len;
    char name[16];
    int64_t hp;
    int64_t coins;
} Player;
```

<!-- file: examples/embed/player.c -->
```c
static TvmArg players(Player *p, size_t n) {
    return (TvmArg){.kind = TVM_INT64_ARRAY, .data = p, .len = n * sizeof *p / 8};
}
```

В Go такую же структуру принимает `Structs`, одну или сразу несколько:

<!-- file: bindings/go/examples/player/main.go -->
```go
type Player struct {
	NameLen int64
	Name    [16]byte
	HP      int64
	Coins   int64
}
```

<!-- file: bindings/go/examples/player/main.go -->
```go
		if _, err := vm.CallWith("hit", truevm.Structs(team[:1]), truevm.Int(30)); err != nil {
```

Структуры, полученные от скрипта, в Go достаёт `truevm.StructsOf`. В Rust их собирает и разбирает
`truevm::Struct`:

<!-- file: crates/truelisp/examples/player.rs -->
```rust
    // A struct crosses the border as int64 slots; `Struct` packs and unpacks them.
    let player = Struct::parse(PLAYER)?;
```

Если функция хоста принимает структуру, после её сигнатуры пишут объявление, в точности как в скрипте:

<!-- file: bindings/go/examples/player/main.go -->
```go
const playerType = "(struct:player str[..16]:name int[0..100]:hp uint16:coins)"
```

<!-- file: bindings/go/examples/player/main.go -->
```go
		"nil:save player:p " + playerType: func(args []truevm.Value) (int64, error) {
```

Если поля отличаются, скрипт не запустится. При вызове скрипта TrueVM проверяет размер структуры и
каждое поле, но имён полей от хоста не видит. Сверить их можно по `Exports`: там к сигнатуре тоже
приписаны объявления.

Пример на четырёх языках: `examples/embed/player.*`, `crates/truelisp/examples/player.rs` и
`bindings/go/examples/player`. Такая раскладка верна для процессоров с порядком байтов little-endian, то
есть почти для всех.

## Скрипт работает с копией

1. TrueVM проверяет аргументы и копирует массив в стек экземпляра.
2. Скрипт читает и меняет копию.
3. Если вызов закончился успешно, изменения записываются в массив хоста.
4. Копия стирается вместе со всем, что скрипт оставил в стеке.

Указателя на вашу память скрипт не получает. После вызова обратиться к массиву ему нечем, и
подсмотреть остатки не сможет даже поддельный байткод.

## Если скрипт остановился на середине

**Массив хоста остаётся точно таким, каким был до вызова.** Причина не важна:

| Что случилось | Что в массиве хоста |
|---|---|
| вызов успешен | все изменения сразу |
| кончилось топливо или стек | ничего не изменилось |
| не прошёл `check` | ничего не изменилось |
| функция хоста вернула ошибку | ничего не изменилось |
| не выполнен `requires` или не подошёл аргумент | скрипт не запускался, ничего не изменилось |
| результат или элемент не поместился в тип | ничего не изменилось |

Если массивов несколько, это верно для всех вместе: половины изменений не бывает.

```lisp
(fn:raise int16[]:xs int16:by
  (for i 0 (len xs)
    (set (at xs i) (check:int[-1000..1000] (+ (at xs i) by)))))

; хост: (raise [1 2 3] 10) => [11 12 13]
; хост: (raise [1 2 995] 10) => остановка: value 1005 is out of range
```

Во втором вызове два элемента копии уже изменились, но хост этого не увидит.

То, что скрипт успел сделать через `extern`, назад не отменяется: напечатанное напечатано. Если
важно «всё или ничего», отдавайте результат массивом, а не вызовами.

## Что проверяется

**На входе** — число аргументов, длина и каждый элемент:

```lisp
(fn:first uint8[4]:xs (at xs 0))

; хост: (first [7 8 9 10]) => 7
; хост: (first [7 8 9]) => остановка: argument 1 must be uint8[4], but it is an array of 3
; хост: (first 7) => остановка: argument 1 must be uint8[4], but it is a number
; хост: (first [7 8 9 300]) => остановка: value 300 is out of range
```

`requires` тоже проверяет TrueVM, и в нём можно говорить о длине:

```lisp
(fn:average int16[]:xs
  (requires (> (len xs) 0))
  (let (int40:sum 0)
    (for i 0 (len xs)
      (set sum (clamp:int40 (+ sum (at xs i)))))
    (/ sum (len xs))))

; хост: (average [10 20 60]) => 30
; хост: (average []) => остановка: arguments break the requires of average
```

**На выходе** каждый элемент должен подойти и к типу в скрипте, и к типу у хоста. Если скрипт
объявил `int64[]`, а у вас массив байтов, число 300 в него не попадёт: вызов вернёт ошибку. Точный
тип в скрипте, например `uint8[]`, избавит от таких сюрпризов.

## Сколько это стоит

- **Место.** Копия лежит в стеке экземпляра, а он по умолчанию 128 КБ. Элемент занимает столько же
  бит, сколько в [обычном массиве](arrays.md#сколько-живёт-массив): картинке 640×480 из `uint24`
  нужно 1,2 МБ. Не хватает — увеличьте `stack`, иначе вызов вернёт `stack limit reached`.
- **Время.** Копирование и проверка занимают около 5 нс на элемент туда и обратно: для поля
  48×32 это 8 мкс, для картинки 640×480 — 1,5 мс.
- **Топливо** на копирование не тратится: размер выбираете вы, а не скрипт.

## Правила для хоста

- Пока идёт вызов, не меняйте массив: в конце победит копия скрипта. Из функции хоста изменений
  скрипта тоже ещё не видно.
- Массив, который скрипт не изменил, TrueVM не трогает. Поэтому на чтение можно отдать и память
  только для чтения, и одни данные нескольким экземплярам сразу.
- Один и тот же массив в двух параметрах станет двумя копиями. Rust такого не позволит, а в Go и C
  останутся изменения из последней.

## Чего ещё нет

Функция хоста не может вернуть массив или записать что-то в массив скрипта. Если скрипту нужны данные
посреди работы, передайте их заранее, при вызове.
