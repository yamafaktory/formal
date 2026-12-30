from typing import Optional

VOWELS = "aeiou" "é"


def host(url: str) -> str:
    if not url.startswith("http://"):
        return url[-3:]
    rest = url[7:].strip()
    for i, c in enumerate(rest):
        if c in ("/", "?"):
            return rest[:i]
    return rest


def vowels(text: str) -> int:
    n = 0
    for c in text:
        if c in VOWELS and c != "u":
            n += ord(c)
    return n


def last(text: str, at: int) -> str:
    return text[at] + text[at:-1] + '\t"\x41'


def picked(name: str, other: str) -> bool:
    return name < other or "ab" not in name and name.find(other) > 0
