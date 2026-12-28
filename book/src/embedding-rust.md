# Встраивание в Rust

Подключите крейты. `truelisp` — это компилятор, без него `truevm` запускает готовый байткод:

```text
[dependencies]
truevm = { path = "../truelisp/crates/truevm" }
truelisp = { path = "../truelisp/crates/truelisp" }
```

У обоих нет внешних зависимостей, и оба запрещают `unsafe`.

<!-- file: crates/truelisp/examples/price.rs -->
```rust
    // 1. Source text to a module.
    let module = truelisp::compile(&src).map_err(|e| e.to_string())?;

    // 2. What the script may do, and how long it may run.
    let host = Host::new().grant("uint32:stock uint16:item", move |args| {
        warehouse.get(args[0] as usize).copied().ok_or("code 1".to_string())
    })?;
    let limits = Limits { fuel: 10_000, ..Limits::default() };

    // 3. An instance.
    let mut vm = Instance::new(module, host, limits).map_err(|e| e.to_string())?;

    // 4. Calls.
    for (base, item) in [(200, 0), (200, 1), (0, 1), (200, 9)] {
        match vm.call("price", &[base, item]) {
            Ok(price) => println!("price({base}, {item}) = {price}"),
            Err(trap) => println!("price({base}, {item}): {trap}"),
        }
    }
```

Запустить:

```sh
cargo run --example price
```

`Host` забирает замыкание, поэтому общее состояние держите в `Rc<RefCell<..>>` или `Rc<Cell<..>>`.
Остановка — это значение `truevm::Trap`, её можно разобрать через `match`.

## Готовый байткод

`Module::encode` превращает модуль в байты, `Module::decode` читает их обратно.
`Instance::new` проверяет байткод перед запуском, даже если он только что скомпилирован:

<!-- file: crates/truevm/examples/embed.rs -->
```rust
    let module = Module::decode(&bytes).map_err(|e| e.to_string())?;
    let limits = Limits { fuel: 10_000, ..Limits::default() };
    let mut vm = Instance::new(module, Host::new(), limits).map_err(|e| e.to_string())?;
    println!("{}", vm.call("add", &[2047, 2047]).map_err(|e| e.to_string())?);
```
