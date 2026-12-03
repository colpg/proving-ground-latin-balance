"""mirror.py: the definitions of Defs.lean again in Python, written from the mathematics and not from the Lean text, for
computing example values and for checking squares before they go to Lean. Imported by the generator and the tools."""
import itertools

def dist(x, y): return sum(abs(a - b) for a, b in zip(x, y))
def is_perm(n, r): return len(r) == n and sorted(r) == list(range(n))
def is_latin(n, t): return len(t) == n and all(is_perm(n, r) for r in t) and all(is_perm(n, [r[c] for r in t]) for c in range(n))
def imb(n, t): return sum(abs(3 * dist(t[i], t[j]) - n * (n + 1)) for i in range(len(t)) for j in range(i + 1, len(t)))
def attains(n, t): return is_latin(n, t) and 3 * imb(n, t) == 4 * n * (n - 1)
def turn(s, k=1): return s[k:] + s[:k]
def near_perfect(n, s):
    a = (n * (n + 1) - 2) // 3
    return n % 3 == 1 and is_perm(n, s) and all(dist(s, turn(s, k)) in (a, a + 2) for k in range(1, n))
def table_of(s): return [turn(s, k) for k in range(len(s))]
def positions(square):
    """the table of positions of a square given by its rows of symbols"""
    n = len(square); t = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n): t[r][square[r][c]] = c
    return t
def imbalance_by_the_paper(square):
    """3 times formula (1) of arXiv:2603.08322, straight from its words: pos(r, s) is the column of symbol s in row r"""
    n = len(square); pos = positions(square)
    return sum(abs(3 * sum(abs(pos[r1][s] - pos[r2][s]) for s in range(n)) - n * (n + 1)) for r1 in range(n) for r2 in range(r1 + 1, n))

if __name__ == "__main__":
    n = 4
    perms = [list(p) for p in itertools.permutations(range(n))]
    print("order 4: near-perfect permutations:", sum(near_perfect(4, p) for p in perms), "of", len(perms), "| a non-example:", next((p for p in perms if not near_perfect(4, p)), None))
    sq = [t for t in itertools.product(perms, repeat=4) if is_latin(4, list(t))]
    vals = sorted(set(imb(4, list(t)) for t in sq)); print("order 4: Latin squares", len(sq), "| values of imb:", vals, "| bound 4n(n-1)/3 =", 4 * 4 * 3 // 3)
    worst = next(list(t) for t in sq if imb(4, list(t)) == vals[-1]); print("a square with the largest imb:", worst, imb(4, worst))
    # the table of positions of the table of positions is the square itself, and the two readings of the imbalance agree
    for t in sq:
        t = [list(r) for r in t]; assert positions(positions(t)) == t and imbalance_by_the_paper(t) == imb(4, positions(t))
    p7 = [list(p) for p in itertools.permutations(range(7))]; np7 = [p for p in p7 if near_perfect(7, p)]
    print("order 7: near-perfect permutations:", len(np7), "of", len(p7), "| first:", np7[0], "| identity is one:", near_perfect(7, list(range(7))))
    s = np7[0]; t = table_of(s); print("order 7 table attains:", attains(7, t), "| imb", imb(7, t), "| 4n(n-1)/3 =", 4 * 7 * 6 // 3, "| dists from row 0:", [dist(s, turn(s, k)) for k in range(1, 7)])
    print("dist [0,1,2,3] [1,3,0,2] =", dist([0, 1, 2, 3], [1, 3, 0, 2]), "| identity 4 table imb:", imb(4, table_of([0, 1, 2, 3])))
