#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
folder=$(mktemp -d)
trap 'rm -rf "$folder"' EXIT

python3 - "$folder" <<'PY'
import json
import runpy
import sys
from pathlib import Path

script = runpy.run_path("scripts/language-releases.py")
folder = Path(sys.argv[1])
locked, known = script["grammars"](), {}
for file in script["LANGUAGES"].glob("*/language.toml"):
    name = file.parent.name
    known[name] = script["tomllib"].loads(file.read_text())["checked"]
    known[script["crate"](name)] = locked[script["crate"](name)]
(folder / "same.json").write_text(json.dumps(known))
(folder / "patch.json").write_text(json.dumps(known | {"go": known["go"] + ".9"}))
(folder / "newer.json").write_text(json.dumps(known | {"go": "go99.1"}))
(folder / "missing.json").write_text(json.dumps({name: held for name, held in known.items() if name != "go"}))
assert script["newer"]("1.100.1", "1.90") and not script["newer"]("1.90.2", "1.90")
PY

expect() {
    local code=0
    scripts/language-releases.py --latest "$folder/$1.json" >"$folder/out" 2>&1 || code=$?
    if [ "$code" != "$2" ] || ! grep -q "$3" "$folder/out"; then
        echo "$1: exit $code, expected $2 and '$3'"
        cat "$folder/out"
        exit 1
    fi
}

expect same 0 'formal knows the newest release'
expect patch 0 'formal knows the newest release'
expect newer 1 '^| go | .* | go99.1 |$'
expect missing 2 '^go: no answer'
echo "language-releases.py: ok"
