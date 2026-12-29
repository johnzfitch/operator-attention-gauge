"""Certificate that the derivation algebra of the Albert table has dimension at most 52.

A derivation is a 27 x 27 matrix D (D b_q = sum_p D[p][q] b_p) with, for all i, j, m,

    sum_k sc[i][j][k] D[m][k] - sum_n D[n][i] sc[n][j][m] - sum_n D[n][j] sc[i][n][m] = 0.

That is a linear system Phi D = 0 in the 729 unknowns D[m][k], one equation per (i, j, m).
dim Der = 729 - rank Phi, so dim Der <= 52 follows from rank Phi >= 677. This script looks
for a square minor of Phi of size 677 that is triangular after ordering its rows and
columns: equation q_t contains unknown e_t with a nonzero coefficient and otherwise only
unknowns e_s with s < t or unknowns outside {e_1, ..., e_677}. Such a minor has a nonzero
determinant, which Lean checks directly (OAG/AlbertDerDim.lean).

Writes OAG/AlbertDerData.lean with the 677 equation indices and unknown indices.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sc = {}
for e in (HERE / "struct.txt").read_text().replace(";", "\n").split("\n"):
    p = e.split()
    if len(p) == 5:
        i, j, k, a, b = map(int, p)
        sc[(i, j, k)] = F(a, b)

N = 27
# nonzero structure constants indexed for fast lookup
by_ij = {}
for (i, j, k), v in sc.items():
    by_ij.setdefault((i, j), []).append((k, v))


def unk(m, k):
    return m * N + k


def equation(i, j, m):
    """Coefficients of the linear form Phi_(i,j,m) on the unknowns D[m'][k']."""
    row = {}

    def add(u, v):
        row[u] = row.get(u, 0) + v
        if row[u] == 0:
            del row[u]

    for k, v in by_ij.get((i, j), []):
        add(unk(m, k), v)                      # sum_k sc[i][j][k] D[m][k]
    for n in range(N):
        v = sc.get((n, j, m))
        if v:
            add(unk(n, i), -v)                 # - sum_n D[n][i] sc[n][j][m]
        v = sc.get((i, n, m))
        if v:
            add(unk(n, j), -v)                 # - sum_n D[n][j] sc[i][n][m]
    return row


eqs = {}
for i in range(N):
    for j in range(N):
        for m in range(N):
            r = equation(i, j, m)
            if r:
                eqs[(i, j, m)] = r
print("nonzero equations:", len(eqs), file=sys.stderr)

# exact rank by sparse Gaussian elimination
rows = [dict(r) for r in eqs.values()]
pivots = {}
for r in rows:
    r = dict(r)
    while r:
        c = min(r)
        if c in pivots:
            pr = pivots[c]
            f = r[c] / pr[c]
            for u, v in pr.items():
                r[u] = r.get(u, 0) - f * v
                if r[u] == 0:
                    del r[u]
        else:
            pivots[c] = r
            break
rank = len(pivots)
print("rank Phi =", rank, " dim Der =", N * N - rank, file=sys.stderr)

# greedy triangular peeling: repeatedly take an equation with exactly one undetermined unknown
determined = set()
order = []        # list of (equation key, unknown)
free_needed = N * N - rank
changed = True
remaining = dict(eqs)
while changed:
    changed = False
    for key in list(remaining):
        r = remaining[key]
        und = [u for u in r if u not in determined]
        if len(und) == 1:
            order.append((key, und[0]))
            determined.add(und[0])
            del remaining[key]
            changed = True
        elif not und:
            del remaining[key]
print("peeled", len(order), "unknowns with no free choices", file=sys.stderr)


def peel(free):
    determined = set(free)
    order = []
    remaining = dict(eqs)
    changed = True
    while changed:
        changed = False
        for key in list(remaining):
            r = remaining[key]
            und = [u for u in r if u not in determined]
            if len(und) == 1:
                order.append((key, und[0]))
                determined.add(und[0])
                del remaining[key]
                changed = True
            elif not und:
                del remaining[key]
    return order, determined


nonpivot = sorted(set(range(N * N)) - set(pivots))
order, det = peel(nonpivot)
print("free = non-pivot columns (%d): peeled %d of %d" % (len(nonpivot), len(order), N * N - len(nonpivot)),
      file=sys.stderr)

assert len(order) + len(nonpivot) <= N * N
U = sorted(set(range(N * N)) - det)             # unknowns left for the dense block
print("dense block unknowns:", len(U), file=sys.stderr)
Uset = set(U)
# candidate rows: every equation, restricted to the dense-block unknowns
cand = []
for key, r in eqs.items():
    rr = {u: v for u, v in r.items() if u in Uset}
    if rr:
        cand.append((key, rr))
# pick independent rows by elimination
picked = []
piv = {}
for key, rr in cand:
    r = dict(rr)
    while r:
        c = min(r)
        if c in piv:
            pr = piv[c]
            f = r[c] / pr[c]
            for u, v in pr.items():
                r[u] = r.get(u, 0) - f * v
                if r[u] == 0:
                    del r[u]
        else:
            piv[c] = r
            picked.append(key)
            break
    if len(picked) == len(U):
        break
assert len(picked) == len(U), (len(picked), len(U))
used = set(k for k, _ in order)
assert not used & set(picked)

# the dense block C (rows picked, columns U) and its exact inverse
nB = len(U)
C = [[eqs[key].get(u, F(0)) for u in U] for key in picked]
A = [row[:] + [F(int(a == b)) for b in range(nB)] for a, row in enumerate(C)]
for c in range(nB):
    p = next(r for r in range(c, nB) if A[r][c] != 0)
    A[c], A[p] = A[p], A[c]
    pv = A[c][c]
    A[c] = [x / pv for x in A[c]]
    for r in range(nB):
        if r != c and A[r][c] != 0:
            f = A[r][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
Cinv = [row[nB:] for row in A]
for a in range(nB):
    for b in range(nB):
        assert sum(C[a][k] * Cinv[k][b] for k in range(nB)) == (1 if a == b else 0)

# sanity: the full 677 x 677 minor is block lower triangular with the stated blocks
nT = len(order)
rowsT = [k for k, _ in order]
colsT = [u for _, u in order]
for t in range(nT):
    r = eqs[rowsT[t]]
    assert r.get(colsT[t], 0) != 0
    for s in range(t + 1, nT):
        assert r.get(colsT[s], 0) == 0
    for u in U:
        assert r.get(u, 0) == 0
print("block triangular certificate: %d + %d = %d" % (nT, nB, nT + nB), file=sys.stderr)


def q(x):
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def triples(keys):
    return "[" + ", ".join("(%d, %d, %d)" % k for k in keys) + "]"


def pairs(us):
    return "[" + ", ".join("(%d, %d)" % (u // N, u % N) for u in us) + "]"


out = HERE.parent / "OAG" / "AlbertDerData.lean"
out.write_text(
    "/-\nGenerated by `data/make_der_certificate.py`: a block-triangular certificate that the\n"
    "derivation equations of the Albert table have rank at least 677. Do not edit by hand.\n-/\n\n"
    "namespace OAG.Albert\n\n"
    "/-- Equations `(i, j, m)` of the triangular block, in order. -/\n"
    "def derRowsT : List (Nat × Nat × Nat) := %s\n\n"
    "/-- Unknowns `(m, k)` (the entry `D m k`) of the triangular block, in order. -/\n"
    "def derColsT : List (Nat × Nat) := %s\n\n"
    "/-- Equations of the dense block. -/\n"
    "def derRowsB : List (Nat × Nat × Nat) := %s\n\n"
    "/-- Unknowns of the dense block. -/\n"
    "def derColsB : List (Nat × Nat) := %s\n\n"
    "/-- The inverse of the dense block, row by row. -/\n"
    "def derCinv : String := \"%s\"\n\n"
    "end OAG.Albert\n"
    % (triples(rowsT), pairs(colsT), triples(picked), pairs(U),
       ";".join(" ".join(q(x) for x in row) for row in Cinv)), encoding="utf-8")
print("wrote", out, "sizes", nT, nB, file=sys.stderr)
