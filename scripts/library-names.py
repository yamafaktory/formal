"""List the functions that the Rust library writes inside a block, such as an `impl` or a trait.

`formal model` refuses a method of the code on a built-in type when the library has one of the same
name, because the text of a file does not say which one Rust picks. A helper inside a function does
not count, unless it takes `self`. The names stand in `library_names` of
`rust/formal-code/languages/rust/language.toml`.

The sources come from https://static.rust-lang.org/dist/rust-src-<version>.tar.xz. Give the folder
`library` in it. With `--write` the script replaces the list, and without it a difference fails.
"""

import pathlib
import re
import sys
import textwrap

FOLDERS = ["core/src", "alloc/src", "std/src/collections", "std/src/num"]
SKIPPED = ("tests", "stdarch", "core_arch", "core_simd", "benches")
FUNCTION = re.compile(
    r"^(?P<blank>[ \t]+)(?P<before>(?:pub(?:\([^)]*\))?\s+)?"
    r"(?:default\s+|const\s+|async\s+|unsafe\s+|extern\s+\"[^\"]*\"\s+)*)"
    r"fn\s+(?P<name>\w+)\s*(?:<[^{;]*?>)?\s*\((?P<own>\s*(?:&\s*(?:'\w+\s+)?)?(?:mut\s+)?self\b)?",
    re.MULTILINE,
)
TABLE = pathlib.Path(__file__).parent.parent / "rust/formal-code/languages/rust/language.toml"
LIST = re.compile(r'(library_names = """\n)(.*?)(\n""")', re.DOTALL)


def inside_function(text, at):
    outer = re.findall(r"^[a-z].*", text[:at], re.MULTILINE)
    return bool(outer) and re.search(r"\bfn ", outer[-1]) is not None


def names(library):
    found = set()
    for folder in FOLDERS:
        for path in (library / folder).rglob("*.rs"):
            if any(part.removesuffix(".rs") in SKIPPED for part in path.parts):
                continue
            text = path.read_text(encoding="utf-8")
            for function in FUNCTION.finditer(text):
                before = function["before"]
                outer = function["blank"] == "    " and not inside_function(text, function.start())
                outer = outer or before.startswith("pub ")
                if "pub(" not in before and (function["own"] or outer):
                    found.add(function["name"])
    return sorted(found)


def main():
    library = pathlib.Path(sys.argv[1])
    found = names(library)
    if len(found) < 500:
        sys.exit(f"{library} does not hold the sources of the Rust library")
    text = TABLE.read_text(encoding="utf-8")
    held = LIST.search(text)[2]
    if "--write" in sys.argv:
        lines = textwrap.fill(" ".join(found), 98, break_on_hyphens=False)
        TABLE.write_text(LIST.sub(lambda part: part[1] + lines + part[3], text), encoding="utf-8")
    elif set(held.split()) != set(found):
        gone = sorted(set(held.split()) - set(found))
        new = sorted(set(found) - set(held.split()))
        sys.exit(f"new: {' '.join(new)}\ngone: {' '.join(gone)}")


main()
