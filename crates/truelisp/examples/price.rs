//! The shop example for Rust: `cargo run --example price`.
use truevm::{Host, Instance, Limits};

fn main() -> Result<(), String> {
    let src = std::fs::read_to_string("examples/embed/price.tl").map_err(|e| e.to_string())?;
    let warehouse = [5, 500, 100];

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
    Ok(())
}
