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

[AGPL-3.0-or-later](LICENSE) с [исключением для встраивания](LICENSE-EXCEPTION.md):

- изменения в самой TrueVM (язык, VM, `tvm`, привязки) нужно открывать под той же лицензией;
- программа, в которую вы встроили TrueVM, и скрипты на TrueLiSP остаются вашими, их код
  раскрывать не нужно и лицензия у них любая;
- в такой программе надо указать, что внутри TrueVM, и дать ссылку на её исходный код.

Юридическую силу имеет английский текст, а это только пересказ.
