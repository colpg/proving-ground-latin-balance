#!/usr/bin/env python3
"""make_answer.py PROBLEM FILE [--theorem NAME]

Writes to standard output a Lean answer to one of this goal's problems `order_N` from a table in FILE.

FILE holds numbers separated by spaces or line ends: either N numbers, a near-perfect permutation of 0 … N - 1, from
which the table is made (its rows are the list turned by 0, 1, …, N - 1 places), or N·N numbers, the table of
positions row by row. The table is checked here first, by Python, and nothing is written if it does not reach the bound.

The answer names each row, proves that the table is a Latin square by one evaluation, works out the sum for each row
against the rows after it by one evaluation each, and adds them up with the lemmas of `Latin/Lemmas.lean`.
`decide +kernel` hands the evaluation to Lean's kernel; `native_decide` is not accepted on this goal."""
import re, sys

args = sys.argv[1:]; name = None
if "--theorem" in args:
    i = args.index("--theorem"); name = args[i + 1]; del args[i:i + 2]
assert len(args) == 2, __doc__
problem, path = args
m = re.fullmatch(r"order_([1-9]\d*)", problem); assert m, "the problem is one of order_N"
import os
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
assert os.path.isfile(os.path.join(here, "proving-ground", "problems", problem + ".toml")), "this goal has no problem %s" % problem
n = int(m.group(1)); nums = [int(x) for x in open(path).read().split()]
dist = lambda x, y: sum(abs(a - b) for a, b in zip(x, y))
if len(nums) == n: t = [nums[k:] + nums[:k] for k in range(n)]
else:
    assert len(nums) == n * n, "FILE holds %d numbers: neither %d nor %d" % (len(nums), n, n * n)
    t = [nums[r * n:(r + 1) * n] for r in range(n)]
ok = lambda r: sorted(r) == list(range(n))
assert len(t) == n and all(ok(r) for r in t) and all(ok([r[c] for r in t]) for c in range(n)), "the table is not a Latin square of order %d" % n
parts = [sum(abs(3 * dist(t[i], t[j]) - n * (n + 1)) for j in range(i + 1, n)) for i in range(n)]
assert 3 * sum(parts) == 4 * n * (n - 1), "the table does not reach the bound: three times its sum is %d, and 4n(n - 1) is %d" % (3 * sum(parts), 4 * n * (n - 1))
ns = "Latin.Answer%d" % n
rows = lambda i: "[%s]" % ", ".join("r%d" % j for j in range(i, n))
out = ["import Latin.Statements", "",
       "/-! Written by tools/make_answer.py from a table of positions of order %d: its rows, the check that it is a Latin" % n,
       "square, the sum for each row against the rows after it, and the lemmas that add these up. -/", "", "namespace " + ns, ""]
out += ["def r%d : List Nat := [%s]" % (i, ", ".join(map(str, r))) for i, r in enumerate(t)]
out += ["", "theorem latin : Latin.isLatin %d %s = true := by decide +kernel" % (n, rows(0)), ""]
out += ["theorem p%d : Latin.part %d r%d %s = %d := by decide +kernel" % (i, n, i, rows(i + 1), parts[i]) for i in range(n)]
# e_i: the sum over the rows from i on, stated as a numeral, so that the next step starts from a numeral again
out += ["", "theorem e%d : Latin.imb %d [] = 0 := Latin.imb_nil %d" % (n, n, n)]
tail = 0
for i in range(n - 1, -1, -1):
    tail += parts[i]
    out.append("theorem e%d : Latin.imb %d %s = %d := Latin.imb_cons p%d e%d" % (i, n, rows(i), tail, i, i + 1))
out += ["", "end " + ns, "", "theorem %s : Latin.%s.Statement :=" % (name or "Latin." + problem, problem),
        "  Latin.attains_intro [%s] %s.latin %s.e0 (by decide)" % (", ".join("%s.r%d" % (ns, j) for j in range(n)), ns, ns), ""]
sys.stdout.write("\n".join(out))
