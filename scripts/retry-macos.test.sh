#!/bin/sh
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/bin"

cat > "$work/bin/gh" <<'STUB'
#!/bin/sh
set -eu
filter=
previous=
for word in "$@"; do
    [ "$previous" != --jq ] || filter=$word
    previous=$word
done
case "$1 $2" in
    "release view") jq -r "$filter" "$STATE/release.json" ;;
    "run list") jq -r "$filter" "$STATE/runs.json" ;;
    "run view") jq -r "$filter" "$STATE/run.json" ;;
    "workflow run") echo "$*" >> "$STATE/started" ;;
    *) echo "unexpected: gh $*" >&2; exit 1 ;;
esac
STUB
chmod +x "$work/bin/gh"

case_is() {
    name=$1 files=$2 runs=$3 status=$4 conclusions=$5 wanted=$6
    rm -f "$work/started"
    jq -n --arg files "$files" \
        '{tagName: "v1.2.3", assets: ($files | split(" ") | map({name: .}))}' > "$work/release.json"
    echo "$runs" > "$work/runs.json"
    jq -n --arg status "$status" --arg all "$conclusions" \
        '{status: $status, jobs: ($all | split(" ") | map({conclusion: .}))}' > "$work/run.json"
    STATE=$work PATH="$work/bin:$PATH" "$root/scripts/retry-macos.sh" > "$work/said"
    started=$(cat "$work/started" 2>/dev/null || true)
    if [ "$started" != "$wanted" ]; then
        echo "retry-macos.test: $name: started '$started', wanted '$wanted'" >&2
        cat "$work/said" >&2
        exit 1
    fi
}

linux="formal-x86_64-unknown-linux-musl.tar.gz formal-x86_64-unknown-linux-musl.tar.gz.sha256"
intel="formal-x86_64-apple-darwin.tar.gz formal-x86_64-apple-darwin.tar.gz.sha256"
arm="formal-aarch64-apple-darwin.tar.gz formal-aarch64-apple-darwin.tar.gz.sha256"
again="workflow run macos-release.yml -f tag=v1.2.3"
one='[{"databaseId": 7}]'

case_is "no machine came" "$linux" "$one" completed "cancelled cancelled" "$again"
case_is "one machine came" "$linux $arm" "$one" completed "cancelled success" "$again"
case_is "no run yet" "$linux" "[]" completed "" "$again"
case_is "an archive without its digest" "$linux $arm formal-x86_64-apple-darwin.tar.gz" "$one" \
    completed "cancelled success" "$again"
case_is "both are there" "$linux $intel $arm" "$one" completed "success success" ""
case_is "a run waits for a machine" "$linux" "$one" queued "" ""
case_is "the build is broken" "$linux" "$one" completed "failure cancelled" ""

echo "retry-macos.test: ok"
