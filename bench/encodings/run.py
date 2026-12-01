"""Run the paired encoding benchmark (docs/BENCHMARK.md, "Church and Scott").

    python3 bench/encodings/run.py OUTDIR [AVON [PROGRAM...]]

OUTDIR is what programs.py wrote; AVON the binary (default build/avon);
PROGRAMs, if given, the only programs run (results.tsv then holds those).
Every program runs in share mode under each tier its encoding has:

    church   plain, --discover, --church, --discover --church
    scott    plain, --discover, --templates (skijack's), --templates --data,
             --discover --data

A run passes when it is NORMAL and reads back the expected numeral.  For
each it records the steps, the best user time of three runs, and the peak
resident set of the last.  Memory is bounded twice: every run gets
--max-nodes=MAX_NODES, and a run whose resident set passes GUARD_MB is
killed and reported KILLED (the machine's rule: one job, under 4 GB); the
guard polls every 0.2 s, so a faster spike can pass it.  A run that does not
end NORMAL runs once, not three times, and a killed run's peak is the guard.
Each run has --fuel=FUEL and prints its normal form within --budget=10^9.
/usr/bin/time -l is macOS's.  Writes OUTDIR/results.tsv and prints a table;
exits nonzero when a run that finished gave a wrong answer or another
status, not for runs the guard killed, which it counts apart.
"""

from __future__ import annotations

import os
import pathlib
import re
import signal
import subprocess
import sys
import tempfile
import time

OUT = pathlib.Path(sys.argv[1])
AVON = sys.argv[2] if len(sys.argv) > 2 else "build/avon"
REPS = 3
FUEL = 10**10
MAX_NODES = 200_000_000          # 1.6 GB of nodes
GUARD_MB = 3500


def tiers(name: str) -> list[tuple[str, str, list[str], pathlib.Path]]:
    c = OUT / "church" / f"{name}.txt"
    d = OUT / "scott" / name
    t = f"--templates={d}"
    return [
        ("church", "plain", [], c),
        ("church", "discover", ["--discover"], c),
        ("church", "church", ["--church"], c),
        ("church", "discover+church", ["--discover", "--church"], c),
        ("scott", "plain", [], d / "main.txt"),
        ("scott", "discover", ["--discover"], d / "main.txt"),
        ("scott", "templates", [t], d / "main.txt"),
        ("scott", "templates+data", [t, "--data"], d / "main.txt"),
        ("scott", "discover+data", ["--discover", "--data"], d / "main.txt"),
    ]


def numeral(nf: str) -> int | None:
    """n when nf is exactly f (f (... (f x))), as avon prints f applied n
    times to x."""
    n = nf.count("f")
    want = "x" if n == 0 else "f (" * (n - 1) + "f x" + ")" * (n - 1)
    return n if nf == want else None


def rss_mb(pid: int) -> int:
    """The resident set of pid and its children, in MB."""
    out = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True).stdout
    rows = [tuple(int(v) for v in line.split()) for line in out.splitlines() if line.strip()]
    keep, grew = {pid}, True
    while grew:
        grew = False
        for p, pp, _ in rows:
            if pp in keep and p not in keep:
                keep.add(p)
                grew = True
    return sum(r for p, _, r in rows if p in keep) // 1024


def once(opts: list[str], path: pathlib.Path):
    cmd = ["/usr/bin/time", "-l", AVON, "reduce", "--strategy=share", f"--fuel={FUEL}",
           f"--max-nodes={MAX_NODES}", "--budget=1000000000", *opts, str(path)]
    with tempfile.TemporaryFile("w+") as fo, tempfile.TemporaryFile("w+") as fe:
        p = subprocess.Popen(cmd, stdout=fo, stderr=fe, text=True)
        killed = False
        while p.poll() is None:
            time.sleep(0.2)
            if rss_mb(p.pid) > GUARD_MB:
                for c in subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True,
                                        text=True).stdout.split():
                    os.kill(int(c), signal.SIGKILL)
                p.kill()
                killed = True
        p.wait()
        fo.seek(0)
        fe.seek(0)
        stdout, stderr = fo.read(), fe.read()
    if killed:
        return "KILLED", None, None, float("nan"), GUARD_MB * 2**20
    lines = stdout.split("\n")
    head = lines[0].split() if lines and lines[0] else ["?", "0"]
    user = float(re.search(r"([\d.]+) user", stderr).group(1))
    rss = int(re.search(r"(\d+)\s+maximum resident set size", stderr).group(1))
    return head[0], int(head[1]) if len(head) > 1 and head[1].isdigit() else None, \
        numeral(lines[1]) if len(lines) > 1 else None, user, rss


def main() -> int:
    expect = dict(line.split("\t") for line in (OUT / "expect.tsv").read_text().split("\n") if line)
    rows, bad, killed = [], 0, 0
    only = set(sys.argv[3:])
    for name, want in expect.items():
        if only and name not in only:
            continue
        for enc, tier, opts, path in tiers(name):
            best, last = None, None
            for _ in range(REPS):
                last = once(opts, path)
                best = last[3] if best is None else min(best, last[3])
                if last[0] != "NORMAL":
                    break
            status, steps, got, _, rss = last
            ok = status == "NORMAL" and got == int(want)
            check = "ok" if ok else "killed" if status == "KILLED" else "FAIL"
            bad += check == "FAIL"
            killed += check == "killed"
            rows.append((name, enc, tier, status, steps, best, rss // 2**20, check))
            print(f"{name:<5} {enc:<6} {tier:<15} {status:<7} {steps!s:>12} {best:7.3f}s "
                  f"{rss // 2**20:>5} MB  {check}", flush=True)
    (OUT / "results.tsv").write_text(
        "program\tencoding\ttier\tstatus\tsteps\tuser_s\tpeak_mb\tcheck\n" +
        "".join("\t".join(str(c) for c in r) + "\n" for r in rows))
    print(f"{len(rows)} runs, {bad} failed, {killed} killed by the memory guard")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
