#!/bin/sh
set -u

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
failures=0

fail() {
    echo "changelog test: $*" >&2
    failures=$((failures + 1))
}

cd "$work" || exit 1
printf '# Changelog\n\nintro\n\n## 1.10.0\n\n### Added\n\n- ten\n\n## 1.1.0\n\n- one\n\n## 1.0.0\n\n' >CHANGELOG.md

expect() {
    got=$("$here/changelog.sh" "$1" 2>/dev/null)
    [ "$(printf '%s' "$got" | tr -s '\n' ' ')" = "$2" ] || fail "$1 gave: $got"
}

refuse() {
    "$here/changelog.sh" "$1" >/dev/null 2>&1 && fail "$1 passed"
}

expect 1.10.0 ' ### Added - ten'
expect 1.1.0 ' - one'
refuse 1.0.0
refuse 1.1
refuse 2.0.0

rm -rf "$work"
[ "$failures" -eq 0 ] || exit 1
echo "changelog test: passed"
