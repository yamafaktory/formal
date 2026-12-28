#!/usr/bin/env python3
import random
import socket
import subprocess
import sys
import time

KINDS = {"sum": sum, "min": min, "max": max, "count": len}


def packed(command):
    parts = [str(word).encode() for word in command]
    return b"*%d\r\n" % len(parts) + b"".join(b"$%d\r\n%s\r\n" % (len(p), p) for p in parts)


def read(file):
    line = file.readline()
    kind, rest = line[:1], line[1:-2]
    if kind in b"+-":
        return kind.decode() + rest.decode()
    if kind == b":":
        return int(rest)
    if kind == b"$":
        return None if int(rest) < 0 else file.read(int(rest) + 2)[:-2].decode()
    if kind == b"*":
        return [read(file) for _ in range(int(rest))]
    raise ValueError(line)


def number(value):
    return float(value.lstrip("+") if isinstance(value, str) else value)


SEQUENCES = 2000


def main(path, folder):
    port = 7391
    argv = [path, "--port", str(port), "--dir", folder, "--update-check", "no"]
    server = subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for _ in range(200):
            try:
                link = socket.create_connection(("127.0.0.1", port))
                break
            except OSError:
                time.sleep(0.05)
        file = link.makefile("rb")

        def ask(commands):
            link.sendall(b"".join(map(packed, commands)))
            return [read(file) for _ in commands]

        pick = random.Random(290)
        broken, first, checks, deletes, refused = 0, None, 0, 0, 0
        for at in range(SEQUENCES):
            key = f"s{at}:"
            made = ask([["TS.CREATE", key, "DUPLICATE_POLICY", "LAST"], *(["TS.CREATE", key + k] for k in KINDS),
                        *(["TS.CREATERULE", key, key + k, "AGGREGATION", k, 10] for k in KINDS)])
            assert set(made) == {"+OK"}, made
            run = []
            for _ in range(pick.randint(1, 8)):
                if pick.random() < 0.65:
                    run.append(["TS.ADD", key, pick.randint(0, 45), pick.randint(1, 9)])
                else:
                    a, b = sorted((pick.randint(0, 45), pick.randint(0, 45)))
                    run.append(["TS.DEL", key, a, b])
            questions = [["TS.RANGE", key + k, "-", "+"] for k in ["", *KINDS]]
            replies = ask([c for step in run for c in [step, *questions]])
            for n, step in enumerate(run):
                said, raw, *rest = replies[n * 6:n * 6 + 6]
                deletes += step[0] == "TS.DEL"
                refused += isinstance(said, str) and said.startswith("-")
                samples = [(t, number(v)) for t, v in raw]
                newest = max((t // 10 for t, _ in samples), default=0)
                buckets = {}
                for t, v in samples:
                    if t // 10 < newest:
                        buckets.setdefault(t // 10 * 10, []).append(v)
                want = [{t: float(f(v)) for t, v in buckets.items()} for f in KINDS.values()]
                got = [{t: number(v) for t, v in series} for series in rest]
                checks += 1
                if want != got:
                    broken += 1
                    if first is None or n + 1 < len(first[0]):
                        first = (run[:n + 1], want[0], got[0])
                    break
        print(f"{SEQUENCES} sequences, {checks} states, {deletes} deletes, {refused} refused commands: {broken} sequences break the rule")
        if first:
            print("shortest:", *(" ".join(map(str, c)) for c in first[0]), sep="\n  ")
            print("  sum wanted", first[1], "got", first[2])
        return 1 if broken else 0
    finally:
        server.kill()
        server.wait()


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
