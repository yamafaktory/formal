#!/bin/sh
set -eu

if [ "$#" -eq 0 ]; then
    root=$(cd "$(dirname "$0")/.." && pwd)
    set -- "$root/rust/formal-lean/lean" "$root/rust/formal-core/lean" "$root/spec" \
        "$root/proofs" "$root/lean_project/Warmup.lean"
fi
export LC_ALL=C.UTF-8
failed=0
for rule in '.{101}:longer than 100 columns' ' +$:end in a space'; do
    found=0
    grep -rnE --include='*.lean' "${rule%%:*}" -- "$@" || found=$?
    case "$found" in
        0) echo "check-lean-format: the lines above ${rule#*:}" >&2; failed=1 ;;
        1) ;;
        *) echo "check-lean-format: grep could not read every path" >&2; exit 2 ;;
    esac
done
exit "$failed"
