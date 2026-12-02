#!/bin/sh
set -u

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
failures=0

fail() {
    echo "check-lean-format test: $*" >&2
    failures=$((failures + 1))
}

hundred=$(printf '∀%.0s' $(seq 1 100))
printf 'theorem t : True := trivial\n%s\n' "$hundred" >"$work/Fits.lean"
printf '%sx\n' "$hundred" >"$work/Long.lean"
printf 'theorem t : True := trivial \n' >"$work/Space.lean"

"$here/check-lean-format.sh" "$work/Fits.lean" >/dev/null 2>&1 || fail "a line of 100 characters was refused"
"$here/check-lean-format.sh" "$work/Long.lean" >/dev/null 2>&1 && fail "a line of 101 characters passed"
"$here/check-lean-format.sh" "$work/Space.lean" >/dev/null 2>&1 && fail "a trailing space passed"
"$here/check-lean-format.sh" "$work/Fits.lean" "$work/Missing.lean" >/dev/null 2>&1 &&
    fail "a missing path passed"
(cd "$work" && "$here/check-lean-format.sh" Long.lean >/dev/null 2>&1) &&
    fail "a relative path to a long line passed"

rm -rf "$work"
[ "$failures" -eq 0 ] && echo "check-lean-format test: ok"
exit "$failures"
