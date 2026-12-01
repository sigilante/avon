#!/usr/bin/env python3
"""DESIGN.md §6.16's table: combinator-benchmarks family C through avon,
share mode with and without --church.

    tests/church_family_c.py [MANIFEST] [AVON]

MANIFEST is family C's manifest (default
~/Code/ski/combinator-benchmarks/manifests/C.jsonl), AVON the binary (default
build/avon).  Every SKI row that halts, its fuel-edge variants left out, runs
twice.  A row passes when both runs are NORMAL, the two normal forms are the
same bytes, and each is f applied to x as many times as the row expects.
Prints one line a row, steps and seconds for each run; exits nonzero on any
failure.
"""

import json
import os
import subprocess
import sys
import time

MANIFEST = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser(
    "~/Code/ski/combinator-benchmarks/manifests/C.jsonl")
AVON = sys.argv[2] if len(sys.argv) > 2 else "build/avon"


def numeral(nf):
    s = nf.replace("(", " ").replace(")", " ").split()
    if not s or s[-1] != "x" or any(t != "f" for t in s[:-1]):
        return None
    return len(s) - 1


def run(term, extra, fuel):
    t0 = time.time()
    p = subprocess.run([AVON, "reduce", "--strategy=share", f"--fuel={fuel}",
                        "--budget=100000000", *extra],
                       input=term, capture_output=True, text=True, timeout=1200)
    lines = p.stdout.split("\n")
    head = lines[0].split() if lines[0] else ["?", "?"]
    return head[0], head[1] if len(head) > 1 else "?", lines[1] if len(lines) > 1 else "", time.time() - t0


bad = rows = 0
for line in open(MANIFEST):
    d = json.loads(line)
    if d["basis"] != "ski" or "fuel" in d["id"].split(".")[-1] or d["expect"].get("status") != "NORMAL":
        continue
    want = d["expect"].get("numeral")
    fuel = max(d["fuel"] * 4, 10**7)
    a = run(d["term"], [], fuel)
    b = run(d["term"], ["--church"], fuel)
    ok = a[0] == b[0] == "NORMAL" and a[2] == b[2] and numeral(a[2]) == want
    rows += 1
    bad += not ok
    print(f"{d['id']:<22} value {want!s:>9}  share {a[1]:>11} {a[3]:6.2f}s  "
          f"--church {b[1]:>11} {b[3]:6.2f}s  {'ok' if ok else 'FAIL'}", flush=True)
print(f"{rows} rows, {bad} failed")
sys.exit(1 if bad else 0)
