#!/bin/sh
set -u

here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failures=0

fail() {
    echo "install test: $*" >&2
    failures=$((failures + 1))
}

cat >"$work/curl" <<'STUB'
#!/bin/sh
exit 22
STUB
chmod +x "$work/curl"

for system in Linux Darwin; do
    cat >"$work/uname" <<STUB
#!/bin/sh
case "\$1" in -s) echo $system ;; -m) echo x86_64 ;; esac
STUB
    chmod +x "$work/uname"
    said=$(PATH="$work:$PATH" FORMAL_VERSION=v9.9.9 sh "$here/install.sh" 2>&1)
    case "$said" in
        *"download failed: https://github.com/yamafaktory/formal/releases/download/v9.9.9/"*) ;;
        *) fail "on $system a failed download names no URL: $said" ;;
    esac
done

case "$said" in
    *"macOS binary"*) ;;
    *) fail "on a Mac a failed download says nothing of the macOS binary: $said" ;;
esac

[ "$failures" -eq 0 ] || exit 1
echo "install test: ok"
