//! A struct lent to a script: `cargo run --example player`.
use truevm::{Host, Instance, Item, Limits, Struct, Value};

const PLAYER: &str = "(struct:player str[..16]:name int[0..100]:hp uint16:coins)";

fn line(player: &Struct, slots: &[i64]) -> String {
    match &player.unpack(slots)[..] {
        [Item::Text(name), Item::Number(hp), Item::Number(coins)] => {
            format!("{} hp={hp} coins={coins}", String::from_utf8_lossy(name))
        }
        other => format!("{other:?}"),
    }
}

fn main() -> Result<(), String> {
    let src = std::fs::read_to_string("examples/embed/player.tl").map_err(|e| e.to_string())?;
    let module = truelisp::compile(&src).map_err(|e| e.to_string())?;

    // A struct crosses the border as int64 slots; `Struct` packs and unpacks them.
    let player = Struct::parse(PLAYER)?;
    let shape = player.clone();
    let host = Host::new().grant_with(&format!("nil:save player:p {PLAYER}"), move |args| {
        if let [Value::Array(p)] = args {
            println!("save {}", line(&shape, &p.iter().collect::<Vec<_>>()));
        }
        Ok(0)
    })?;
    let mut vm = Instance::new(module, host, Limits::default()).map_err(|e| e.to_string())?;

    let new = |name: &str, hp, coins| player.pack(&[Item::Text(name.into()), Item::Number(hp), Item::Number(coins)]);
    let mut team = [new("Лис", 50, 7)?, new("Ёж", 80, 30)?, new("Сова", 10, 5)?].concat();
    let size = player.slots();
    for _ in 0..2 {
        vm.call_with("hit", [(&mut team[..size]).into(), 30.into()]).map_err(|t| t.to_string())?;
    }
    println!("now {}", line(&player, &team[..size]));

    vm.call_with("richest", [(&mut team).into()]).map_err(|t| t.to_string())?;
    println!("richest: {}", vm.result().text());

    team[3] = 101; // hp, and the type says 0..100
    if let Err(trap) = vm.call_with("richest", [(&mut team).into()]) {
        println!("{trap}");
    }
    Ok(())
}
