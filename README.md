# TrueLiSP

Маленький типизированный Lisp для встраивания и безопасного запуска чужого кода. Прототип.

Репозиторий называется `truevm`: в нём всё, что нужно для запуска TrueLiSP, — язык, виртуальная
машина TrueVM, программа `tvm`, привязки и учебник.

- **[TrueLispBook](book/src/SUMMARY.md)** — учебник: язык, контракты, встраивание
- [Справочник по языку](book/src/reference.md)
- [TrueLab](book/src/truelab.md) — программа на Go и Fyne со встроенной TrueVM

```
cargo build --release
target/release/tvm '(fn:add int12:a int12:b (+ a b)) (add 2047 2047)'
```

| Папка | Что внутри |
|---|---|
| `crates/truevm` | VM и верификатор, встраивается без компилятора |
| `crates/truelisp` | компилятор и доказатель |
| `crates/truevm-capi` | C API: `libtvm.a`, `libtvm.so`, `truevm.h` |
| `crates/tvm` | программа `tvm` и тест книги |
| `bindings/go` | пакет для Go |
| `apps/truelab` | TrueLab |
| `examples/embed` | две задачи на C и Python: вызов функции и массив от хоста; на Rust и Go они рядом с крейтом и пакетом |
| `book` | TrueLispBook в формате mdBook |

`./check.sh` проверяет всё сразу, `bench/run.sh` сравнивает скорость с Python.

## Лицензия

[BSD-2-Clause](LICENSE). TrueVM можно встраивать, менять и распространять в любых программах,
открытых и закрытых. Нужно только сохранить текст лицензии с именем автора.
