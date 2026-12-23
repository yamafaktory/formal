#!/bin/sh
set -eu

[ $# -eq 1 ] || {
    echo "usage: scripts/touches-core.sh <base>" >&2
    exit 2
}

base=$(git merge-base "$1" HEAD)

unversioned() {
    git cat-file -e "$1:$2" 2>/dev/null || return 1
    git show "$1:$2" | awk -v manifest="$3" '
        /^name = "formal-/ { crate = 1 }
        /^version = / && (crate || manifest) { crate = 0; next }
        { print }
    '
}

only_version() {
    manifest=0
    [ "$1" = rust/Cargo.toml ] && manifest=1
    before=$(unversioned "$base" "$1" "$manifest") || return 1
    after=$(unversioned HEAD "$1" "$manifest") || return 1
    [ "$before" = "$after" ]
}

paths=$(git diff --no-renames --name-only "$base" HEAD)
while read -r path; do
    case "$path" in
        '' | site/* | CHANGELOG.md) continue ;;
        rust/Cargo.toml | rust/Cargo.lock) only_version "$path" && continue ;;
    esac
    echo true
    exit
done <<EOF
$paths
EOF
echo false
