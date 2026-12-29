# Встраивание в Go

Пакет `truevm` лежит в `bindings/go`. Ему нужны Go 1.22, компилятор C (cgo) и собранная
библиотека:

```sh
cargo build --release
```

Подключите пакет в `go.mod` своей программы:

```text
require truevm v0.0.0

replace truevm => ../truelisp/bindings/go
```

Библиотека линкуется статически, поэтому программа остаётся одним файлом. Она вырастает
примерно на 700 КБ.

## Модуль, хост, экземпляр, вызов

<!-- file: bindings/go/examples/price/main.go -->
```go
	// 1. Source text to a module.
	module, err := truevm.Compile(string(src))
	if err != nil {
		log.Fatal(err)
	}
	defer module.Close()

	// 2. What the script may do, and how long it may run.
	host := truevm.Host{
		"uint32:stock uint16:item": func(args []int64) (int64, error) {
			if args[0] >= int64(len(warehouse)) {
				return 0, errNoItem
			}
			return warehouse[args[0]], nil
		},
	}

	// 3. An instance.
	vm, err := module.New(host, truevm.Limits{Fuel: 10_000})
	if err != nil {
		log.Fatal(err)
	}
	defer vm.Close()
```

Ключ в `truevm.Host` — это в точности то, что скрипт пишет в `extern`. Число и типы аргументов
проверены до вызова вашей функции, поэтому `args[0]` здесь точно есть и лежит в `uint16`.
Значения `bool` — это 0 и 1.

<!-- file: bindings/go/examples/price/main.go -->
```go
		price, err := vm.Call("price", q[0], q[1])
		switch {
		case err == nil:
			fmt.Printf("price(%d, %d) = %d\n", q[0], q[1], price)
		case errors.Is(err, errNoItem):
			fmt.Printf("price(%d, %d): no such item\n", q[0], q[1])
		default:
			fmt.Printf("price(%d, %d): %v\n", q[0], q[1], err)
		}
```

Запустить пример целиком:

```sh
cd bindings/go
go run ./examples/price
```

## Ошибки

Все ошибки пакета имеют тип `*truevm.Error`. Вид ошибки узнают через `errors.Is`:

<!-- file: apps/truelab/ui/ui.go -->
```go
	case errors.Is(err, truevm.OutOfFuel):
		what = "Кончилось топливо"
```

Ошибка, которую вернула ваша функция, не теряется: `errors.Is(err, errNoItem)` находит её
сквозь скрипт. Паника в вашей функции тоже дойдёт до того, кто вызвал `Call`.

После остановки экземпляром можно пользоваться дальше.

## Что ещё нужно знать

- **Закрывайте** модули и экземпляры через `Close`. Память принадлежит не Go, сборщик мусора её
  не освободит. Модуль можно закрыть сразу после `New`.
- **Один экземпляр — одна горутина.** Одновременный вызов не испортит память, а вернёт
  `truevm.Busy`. Для параллельной работы сделайте несколько экземпляров из одного модуля.
- **Вызов скрипта из его же функции хоста** тоже вернёт `Busy`.
- **Срез `args`** живёт только до выхода из функции. Нужен дольше — скопируйте.
- **Права скрипта** до запуска покажет `module.Imports()`, функции — `module.Exports()`.
- **После пересборки `libtvm.a`** Go не замечает, что внешняя библиотека изменилась, и оставляет
  старую программу. Заставить его слинковать заново, не пересобирая всё, можно так:

```sh
go build -ldflags "-X main.tvm=$(sha256sum ../truelisp/target/release/libtvm.a | cut -c1-16)"
```

## Скорость

На машине разработки `Call` занимает около 0,4 мкс, а вызов функции Go из скрипта — около
0,1 мкс. Почти всё это — цена перехода через cgo. Сами вычисления намного дешевле, поэтому
выгодно меньше ходить через границу: одна функция `fill-row` лучше 48 вызовов `put`, а лучше всего
[отдать весь массив](host-arrays.md) через `CallWith`.

Измерить у себя:

```sh
go test -run xxx -bench . .
```
