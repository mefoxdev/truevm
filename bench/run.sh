#!/bin/sh
# Best of 5 wall-clock times, process start included.
cd "$(dirname "$0")/.." && cargo build --release -q || exit 1
python3 - <<'PY'
import subprocess, time
def best(cmd):
    ts = []
    for _ in range(5):
        t = time.perf_counter()
        out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.split()[0]
        ts.append(time.perf_counter() - t)
    return min(ts), out
for f, n in [("fib", "32"), ("sum", "20000000"), ("primes", "200000"), ("sieve", "1000000")]:
    a, x = best(["target/release/tvm", "run", "bench/bench.tl", f, n, "--fuel", "100000000000"])
    b, y = best(["python3", "bench/bench.py", f, n])
    assert x == y, (f, x, y)
    print(f"{f:7} {n:>9}  TrueVM {a:6.3f} s  Python {b:6.3f} s  {b / a:5.1f}x")
PY
