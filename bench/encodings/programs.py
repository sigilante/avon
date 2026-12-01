"""The paired encoding benchmark's programs (docs/BENCHMARK.md, "Church and
Scott").

    python3 bench/encodings/programs.py OUTDIR

Each program is one algorithm written twice: for Church numerals and lists,
as aviary rules compiled by aviary's bracket abstraction (the spelling
combinator-benchmarks family C uses and `--church` matches), and for Scott
numerals and lists, as a SKIjack program compiled by skijack.  Run it with
skijack and aviary_kernel on the path, at Avon's pins (tests/pins.sh).

For each program NAME it writes OUTDIR/church/NAME.txt, the term applied to
the atoms f and x, and OUTDIR/scott/NAME/: skijack's templates, its numeral
operations (words.tsv) and main.txt, the program's toF applied to f and x.
Both read back as f applied to x as many times as the answer, which
OUTDIR/expect.tsv records, computed here in Python.

The iter pairs write FACT and the list's construction by iterating a
numeral, as Church programs usually are, and the Scott side runs the same
iteration (itern); the recursive pairs count down with a predecessor at
every step, which costs Church a pass through pairs each time.

Each pair destructures in its encoding's own way: a Church program takes a
numeral's predecessor and a list's tail through pairs, as Church encoding
must, and a Scott program by a case.  Each takes a predecessor once and
shares it (FIB1, ACK1 bind it, as a Scott case binds its field).  Each
uses its operations in their cheap order: skijack's natAdd and natMul
recurse on their second argument, so the small operand goes there
(`natMul (fact m) n`, `natAdd (suml t) h`); Church's ADD iterates its first
argument and MUL composes, so SUML's `ADD h acc` iterates the element.

What still differs, by encoding: Church recursion is aviary's Y, Scott's is
skijack's own; the readback is the Church numeral applied to f and x, about
one step a unit, against Scott's toF, a recursion of about eight; and
Church's UPTOF takes a predecessor through pairs at every element, so its
list costs more to build than Scott's.
"""

from __future__ import annotations

import pathlib
import sys

sys.setrecursionlimit(1_000_000)

from aviary_kernel.abstraction import expand              # noqa: E402
from aviary_kernel.environment import Environment         # noqa: E402
from aviary_kernel.parser import Alias, Rule, parse_cell  # noqa: E402
from aviary_kernel.terms import pretty                    # noqa: E402

import skijack                                            # noqa: E402
from skijack.templates import templates, write, write_words  # noqa: E402

CHURCH_RULES = """
TRUE x y -> x
FALSE x y -> y
ISZERO n -> n (K FALSE) TRUE
CPAIR x y f -> f x y
CFST p -> p TRUE
CSND p -> p FALSE
SUCC n f x -> f (n f x)
ADD m n f x -> m f (n f x)
MUL m n f -> m (n f)
PSTEP f g h -> h (g f)
PRED n f x -> n (PSTEP f) (K x) I
SUB m n -> n PRED m
FACTF r n -> ISZERO n C1 (MUL n (r (PRED n)))
FIBF r n -> ISZERO n C0 (FIB1 r (PRED n))
FIB1 r p -> ISZERO p C1 (ADD (r p) (r (PRED p)))
ACKF r m n -> ISZERO m (SUCC n) (ACK1 r m (PRED m) n)
ACK1 r m p n -> ISZERO n (r p C1) (r p (r m (PRED n)))
LNIL c n -> n
LCONS h t c n -> c h (t c n)
UPTOF r k acc -> ISZERO k acc (r (PRED k) (LCONS k acc))
SUML l -> l ADD C0
HEADK h t -> h
HEADL l -> l HEADK C0
TSTEP h p -> CPAIR (CSND p) (LCONS h (CSND p))
TAILL l -> CFST (l TSTEP (CPAIR LNIL LNIL))
NTHL k l -> HEADL (k TAILL l)
FSTEPI p -> CPAIR (SUCC (CFST p)) (MUL (SUCC (CFST p)) (CSND p))
FACTI n -> CSND (n FSTEPI (CPAIR C0 C1))
USTEP p -> CPAIR (SUCC (CFST p)) (LCONS (SUCC (CFST p)) (CSND p))
UPTOI k -> CSND (k USTEP (CPAIR C0 LNIL))
"""

SCOTT_PRELUDE = """
nat  === Zero | Suc nat
list === Nil | Cons nat list
toF n f x = n |> { Zero x ; Suc m f (toF m f x) }
fact n = n |> { Zero Suc Zero ; Suc m natMul (fact m) n }
fib n = n |> { Zero Zero ; Suc m m |> { Zero Suc Zero ; Suc k natAdd (fib m) (fib k) } }
ack m n = m |> { Zero Suc n ; Suc p n |> { Zero ack p (Suc Zero) ; Suc q ack p (ack m q) } }
upto k acc = k |> { Zero acc ; Suc j upto j (Cons k acc) }
suml l = l |> { Nil Zero ; Cons h t natAdd (suml t) h }
headl l = l |> { Nil Zero ; Cons h t h }
taill l = l |> { Nil Nil ; Cons h t t }
nthl k l = k |> { Zero headl l ; Suc j nthl j (taill l) }
pn === P nat nat
pl === Q nat list
itern n f x = n |> { Zero x ; Suc m f (itern m f x) }
fstepi p = p |> { P k acc P (Suc k) (natMul acc (Suc k)) }
facti n = itern n fstepi (P Zero (Suc Zero)) |> { P k acc acc }
ustep p = p |> { Q j l Q (Suc j) (Cons (Suc j) l) }
uptoi k = itern k ustep (Q Zero Nil) |> { Q j l l }
"""


def fact(n: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def fib(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def ack(m: int, n: int) -> int:
    return {0: n + 1, 1: n + 2, 2: 2 * n + 3, 3: 2 ** (n + 3) - 3}[m]


#: name: (Church source, Scott source over numerals named n<k>, answer)
PROGRAMS = {
    "add":  ("ADD {5000} {5000}", "natAdd {5000} {5000}", 10000),
    "mul":  ("MUL {300} {300}", "natMul {300} {300}", 90000),
    "sub":  ("SUB {3000} {1000}", "natSub {3000} {1000}", 2000),
    "fact": ("Y FACTF {8}", "fact {8}", fact(8)),
    "fib":  ("Y FIBF {22}", "fib {22}", fib(22)),
    "ack":  ("Y ACKF {3} {5}", "ack {3} {5}", ack(3, 5)),
    "sum":  ("SUML (Y UPTOF {1000} LNIL)", "suml (upto {1000} Nil)", 1000 * 1001 // 2),
    "nth":  ("NTHL {300} (Y UPTOF {600} LNIL)", "nthl {300} (upto {600} Nil)", 301),
    # the same three by iterating a numeral, as Church programs usually are
    # written: a pair (k, acc) stepped n times, counting up; the list is
    # built by consing k + 1 onto the front, so it runs 600 .. 1
    "fact.iter": ("FACTI {8}", "facti {8}", fact(8)),
    "sum.iter":  ("SUML (UPTOI {1000})", "suml (uptoi {1000})", 1000 * 1001 // 2),
    "nth.iter":  ("NTHL {300} (UPTOI {600})", "nthl {300} (uptoi {600})", 300),
}


def numerals(src: str) -> list[int]:
    out, i = [], 0
    while (i := src.find("{", i)) >= 0:
        j = src.index("}", i)
        out.append(int(src[i + 1:j]))
        i = j + 1
    return out


def church(env: Environment, src: str) -> str:
    for k in set(numerals(src)) | {0, 1}:
        name = f"C{k}"
        if name not in env.definitions:
            body = "x"
            for _ in range(k):
                body = f"f ({body})"
            define(env, f"{name} f x -> {body}")
    text = src.replace("{", "C").replace("}", "")
    return env.pretty(expand(parse_cell(text)[0].expr, env))


def scott(src: str) -> str:
    """The Scott side; each literal n<k> a chain of definitions, s<i> = Suc
    s<i-1>, since skijack nests an expression 256 levels at most."""
    top = max(numerals(src))
    nums = "s0 = Zero\n" + "".join(f"s{i} = Suc s{i - 1}\n" for i in range(1, top + 1))
    nums += "".join(f"n{k} = s{k}\n" for k in sorted(set(numerals(src))))
    return SCOTT_PRELUDE + nums + "main = toF (" + src.replace("{", "n").replace("}", "") + ")\n"


def define(env: Environment, src: str) -> None:
    for st in parse_cell(src):
        if isinstance(st, Rule):
            env.define_rule(st.name_token.canonical, tuple(t.canonical for t in st.var_tokens), st.expr)
        elif isinstance(st, Alias):
            env.define_alias(st.name_token.canonical, st.expr)
        else:
            raise ValueError(f"not a definition: {st}")


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        print(__doc__.strip().split("\n\n")[1], file=sys.stderr)
        return 2
    out = pathlib.Path(argv[0])
    (out / "church").mkdir(parents=True, exist_ok=True)
    env = Environment()
    define(env, CHURCH_RULES)
    rows = []
    for name, (csrc, ssrc, want) in PROGRAMS.items():
        (out / "church" / f"{name}.txt").write_text(church(env, csrc) + " f x\n")
        d = out / "scott" / name
        d.mkdir(parents=True, exist_ok=True)
        src = scott(ssrc)
        (d / "program.ski").write_text(src)
        exp = skijack.compile(src, lexicon="ascii", inline=True)
        write(templates(exp), d / "templates.tsv", d / "template_terms.tsv")
        write_words(exp, d / "words.tsv")
        (d / "main.txt").write_text(pretty(exp.terms["main"]) + " f x\n")
        rows.append(f"{name}\t{want}\n")
        print(name, want, flush=True)
    (out / "expect.tsv").write_text("".join(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
