//! Text to and from a script: `cargo run --example message`.
use truevm::{Host, Instance, Limits, Value};

fn main() -> Result<(), String> {
    let src = std::fs::read_to_string("examples/embed/message.tl").map_err(|e| e.to_string())?;
    let module = truelisp::compile(&src).map_err(|e| e.to_string())?;

    let host = Host::new().grant_with("nil:show str:text", |args| {
        if let [Value::Array(text)] = args {
            println!("{}", text.text());
        }
        Ok(0)
    })?;
    let mut vm = Instance::new(module, host, Limits::default()).map_err(|e| e.to_string())?;

    // Text for the script.
    let mut player = "Лиса".to_string().into_bytes();
    vm.call_with("found", [(&mut player).into(), 1.into(), 250.into()]).map_err(|t| t.to_string())?;

    // Text from the script.
    vm.call("item-name", &[7]).map_err(|t| t.to_string())?;
    println!("{}", vm.result().text());
    Ok(())
}
