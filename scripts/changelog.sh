#!/bin/sh
set -eu

[ $# -eq 1 ] || {
    echo "usage: scripts/changelog.sh <version>, e.g. 1.1.0" >&2
    exit 2
}

section=$(awk -v heading="## $1" '
    /^## / { inside = $0 == heading; next }
    inside { print }
' CHANGELOG.md)
[ -n "$(printf '%s' "$section" | tr -d '[:space:]')" ] || {
    echo "changelog: CHANGELOG.md says nothing about $1" >&2
    exit 1
}
printf '%s\n' "$section"
