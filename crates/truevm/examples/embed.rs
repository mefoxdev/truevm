//! Smallest useful host: load untrusted bytecode and call one function.
use truevm::{Host, Instance, Limits, Module};

fn main() -> Result<(), String> {
    let path = std::env::args().nth(1).ok_or("usage: embed FILE.tvm")?;
    let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
    let module = Module::decode(&bytes).map_err(|e| e.to_string())?;
    let limits = Limits { fuel: 10_000, ..Limits::default() };
    let mut vm = Instance::new(module, Host::new(), limits).map_err(|e| e.to_string())?;
    println!("{}", vm.call("add", &[2047, 2047]).map_err(|e| e.to_string())?);
    Ok(())
}
