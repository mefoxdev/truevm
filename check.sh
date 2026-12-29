#!/bin/sh
# Builds and checks everything: the language, every way to embed it, the book.
# Needs cargo, clang, python3 and Go. Independent parts run at the same time.
cd "$(dirname "$0")" || exit 1
out=$(mktemp -d) && trap 'rm -rf "$out"' EXIT

cargo build --release -q && cargo build --release -q -p truelisp --examples && cargo test --workspace --no-run -q || exit 1

# Go does not notice that libtvm.a changed; a new -X value makes it link again.
lib=target/release/libtvm.a
relink="-X main.tvm=$(cksum < $lib | tr -d ' ')"
include=crates/truevm-capi/include
warn="-std=c11 -D_DEFAULT_SOURCE -Wall -Wextra -Werror"
libs="$lib -lpthread -ldl -lm"

part() { # part NAME COMMAND: runs in the background, keeps output for a failure
    (if sh -c "$2" > "$out/$1.log" 2>&1; then echo "ok    $1"; else
        echo "FAIL  $1"; tail -40 "$out/$1.log"; touch "$out/failed"; fi) &
}

part rust "cargo test --workspace -q"
part clippy "cargo clippy --workspace --all-targets -q --target-dir target/clippy -- -D warnings"
part c-api "clang $warn -g -fsanitize=address,undefined -I$include crates/truevm-capi/tests/capi.c $libs -o $out/capi && $out/capi"
part go "cd bindings/go && test -z \"\$(gofmt -l .)\" && go vet ./... && go test -race -ldflags '$relink' ./..."
# The `ci` tag swaps Fyne's OpenGL driver for an off-screen one.
part truelab "cd apps/truelab && test -z \"\$(gofmt -l .)\" && go vet -tags ci ./... && go test -race -tags ci -ldflags '$relink' ./..."
part price "
    clang $warn -I$include examples/embed/main.c $libs -o $out/price && $out/price > $out/c.txt &&
    python3 examples/embed/main.py > $out/python.txt &&
    target/release/examples/price > $out/rust.txt &&
    (cd bindings/go && go run -ldflags '$relink' ./examples/price) > $out/go.txt &&
    cmp $out/c.txt $out/python.txt && cmp $out/c.txt $out/rust.txt &&
    test \"\$(head -3 $out/c.txt)\" = \"\$(head -3 $out/go.txt)\""
part poison "
    clang $warn -I$include examples/embed/poison.c $libs -o $out/poison && $out/poison > $out/poison-c.txt &&
    python3 examples/embed/poison.py > $out/poison-python.txt &&
    target/release/examples/poison > $out/poison-rust.txt &&
    (cd bindings/go && go run -ldflags '$relink' ./examples/poison) > $out/poison-go.txt &&
    cmp $out/poison-c.txt $out/poison-python.txt && cmp $out/poison-c.txt $out/poison-rust.txt &&
    cmp $out/poison-c.txt $out/poison-go.txt"
wait
test ! -e "$out/failed"
