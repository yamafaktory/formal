#!/usr/bin/env python3
import argparse
import json
import os
import re
import sys
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LANGUAGES = ROOT / "rust" / "formal-code" / "languages"
LOCK = ROOT / "rust" / "Cargo.lock"


def parts(version: str) -> tuple[int, ...]:
    return tuple(int(number) for number in re.findall(r"\d+", version))


def newer(latest: str, checked: str) -> bool:
    known = parts(checked)
    return parts(latest)[: len(known)] > known


def fetch(link: str) -> dict | list:
    headers = {"User-Agent": "formal-language-releases"}
    if link.startswith("https://api.github.com/") and "GITHUB_TOKEN" in os.environ:
        headers["Authorization"] = f"Bearer {os.environ['GITHUB_TOKEN']}"
    with urllib.request.urlopen(urllib.request.Request(link, headers=headers), timeout=30) as page:
        return json.load(page)


def release(source: str) -> str:
    site, _, name = source.partition("/")
    match site:
        case "endoflife.date":
            return fetch(f"https://endoflife.date/api/{name}.json")[0]["latest"]
        case "github.com":
            return fetch(f"https://api.github.com/repos/{name}/releases/latest")["tag_name"]
    raise ValueError(f"no such source: {source}")


def grammars() -> dict[str, str]:
    packages = tomllib.loads(LOCK.read_text())["package"]
    return {package["name"]: package["version"] for package in packages}


def crate(language: str) -> str:
    return f"tree-sitter-{language.replace('_', '-')}"


def rows(latest: dict[str, str] | None) -> tuple[list[str], list[str]]:
    locked, found, failed = grammars(), [], []
    for file in sorted(LANGUAGES.glob("*/language.toml")):
        name = file.parent.name
        language = tomllib.loads(file.read_text())
        checks = [(name, language["checked"], lambda: release(language["releases"]))] if "releases" in language else []
        if crate(name) in locked:
            checks.append((crate(name), locked[crate(name)],
                           lambda: fetch(f"https://crates.io/api/v1/crates/{crate(name)}")["crate"]["max_stable_version"]))
        for subject, checked, ask in checks:
            try:
                now = ask() if latest is None else latest[subject]
            except (OSError, KeyError, IndexError, ValueError) as failure:
                failed.append(f"{subject}: no answer ({type(failure).__name__}: {failure})")
                continue
            if newer(now, checked):
                found.append(f"| {subject} | {checked} | {now} |")
    return found, failed


def main() -> None:
    parser = argparse.ArgumentParser(description="List each language and each grammar with a release that formal does not know.")
    parser.add_argument("--latest", type=Path, help="read the newest versions from this JSON file, not from the network")
    arguments = parser.parse_args()
    found, failed = rows(json.loads(arguments.latest.read_text()) if arguments.latest else None)
    if failed:
        print("\n".join(failed), file=sys.stderr)
        sys.exit(2)
    if not found:
        print("formal knows the newest release of each language and each grammar")
        return
    print("\n".join(["| Name | formal knows | Newest |", "|---|---|---|", *found]))
    sys.exit(1)


if __name__ == "__main__":
    main()
