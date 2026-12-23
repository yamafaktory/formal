#!/bin/sh
set -u

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
failures=0

fail() {
    echo "touches-core test: $*" >&2
    failures=$((failures + 1))
}

cd "$work" || exit 1
git init -q -b main
git config user.email test@example.com
git config user.name test
git config commit.gpgsign false
mkdir -p site rust/src
printf '<p>page</p>\n' >site/index.html
printf 'fn main() {}\n' >rust/src/main.rs
cat >rust/Cargo.toml <<'EOF'
[workspace.package]
version = "1.0.0"

[workspace.dependencies]
serde = { version = "2.0.0" }
EOF
cat >rust/Cargo.lock <<'EOF'
[[package]]
name = "formal-core"
version = "1.0.0"

[[package]]
name = "serde"
version = "2.0.0"
EOF
git add -A
git commit -q -m base

replace() {
    file=$1
    from=$2
    to=$3
    awk -v from="$from" -v to="$to" '$0 == from { $0 = to } { print }' "$file" >"$file.new"
    mv "$file.new" "$file"
}

bump() {
    replace rust/Cargo.toml 'version = "1.0.0"' 'version = "1.0.1"'
    replace rust/Cargo.lock 'version = "1.0.0"' 'version = "1.0.1"'
}

start() {
    git checkout -q -b "$1" main
    name=$1
}

expect() {
    git add -A
    git commit -q --allow-empty -m "$name"
    got=$("$here/touches-core.sh" main 2>&1)
    [ "$got" = "$1" ] || fail "$name: expected $1, got $got"
}

start nothing && expect false
start site && printf '<p>new</p>\n' >site/index.html && expect false
start new-site-file && printf 'x\n' >site/extra.css && expect false
start deleted-site-file && rm site/index.html && expect false
start version-bump && bump && expect false
start changelog && printf 'x\n' >CHANGELOG.md && expect false
start version-bump-and-site && bump && printf '<p>new</p>\n' >site/index.html && expect false
start code && printf 'fn main() { }\n' >rust/src/main.rs && expect true
start code-and-version-bump && bump && printf 'fn main() { }\n' >rust/src/main.rs && expect true
start new-file-elsewhere && printf 'x\n' >README.md && expect true
start dependency-bump && replace rust/Cargo.lock 'version = "2.0.0"' 'version = "2.0.1"' && expect true
start dependency-in-manifest &&
    replace rust/Cargo.toml 'serde = { version = "2.0.0" }' 'serde = { version = "2.0.1" }' &&
    expect true
start deleted-lock && rm rust/Cargo.lock && expect true
start moved-into-site && git mv rust/src/main.rs site/main.rs && expect true

"$here/touches-core.sh" missing >/dev/null 2>&1 && fail "an unknown base did not fail"

cd /
rm -rf "$work"
[ "$failures" -eq 0 ] && echo "touches-core test: ok"
exit "$failures"
