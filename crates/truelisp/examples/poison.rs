//! An array lent to a script: `cargo run --example poison`.
use truevm::{Host, Instance, Limits};

fn main() -> Result<(), String> {
    let src = std::fs::read_to_string("examples/embed/poison.tl").map_err(|e| e.to_string())?;
    let module = truelisp::compile(&src).map_err(|e| e.to_string())?;
    let mut vm = Instance::new(module, Host::new(), Limits::default()).map_err(|e| e.to_string())?;

    let mut hp: Vec<u8> = vec![100, 30, 55, 8];
    for change in [None, None, Some(101)] {
        if let Some(broken) = change {
            hp[2] = broken; // the script was promised 0..100
        }
        match vm.call_with("poison", [(&mut hp).into(), 30.into()]) {
            Ok(alive) => print!("alive: {alive}, hp:"),
            Err(trap) => print!("{trap}, hp:"), // hp is as it was before the call
        }
        hp.iter().for_each(|x| print!(" {x}"));
        println!();
    }
    Ok(())
}
