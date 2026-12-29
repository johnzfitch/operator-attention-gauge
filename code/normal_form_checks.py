#!/usr/bin/env python3
"""normal_form_checks.py --- exact checks of the statements added in round 5 of
"When is operator-valued attention more than scalar attention?".

Run from this directory:  python normal_form_checks.py
(saved run: normal_form_checks_output.txt).  Needs sympy.

Everything here is exact (sympy Rationals) except the row prop:roleleading-pq, which
uses double precision because it involves matrix exponentials and logarithms.

Rows, in order (each printed line starts with the row label):
  prop:normalform     the normal form: in the gauges of thm:starflat every root edge and
                      every role bridge becomes I and every other edge map becomes its
                      transported root loop; a further gauge acts on the transported
                      loops by one simultaneous conjugation
  cor:positive        a negative scalar loop: T_{3<-2} = -I gives H_321 = -I
  prop:headwidth      O D_ij P with O, P square: loops are O diag(positive) O^{-1}
  ex:ordinary         the four multi-head instances: one head; two rank-one heads
                      (loop diag(1, 12)); two full-width heads I and Omega (loop -5I+5Omega,
                      transported loops commute); three full-width heads I, Omega,
                      D = diag(1, 2) on four causal tokens (no common eigenvector)
  two-heads           two heads with M_1 invertible: transported loops always commute
  cor:quartic-proj    the projective score q(H) at H = I + e^2 Z + e^4 Y, symbolic
  sec:sym3-frames     x^T B y under independent substitutions: B' = P^T B Q
  prop:roleleading-pq the pure terms p(x), q(y) of the order-e^2 logarithm cancel
  two-heads-r6        (added 2026-12-22) two heads, neither invertible: transported loops
                      commute; heads I and N on three tokens: loop I + 5N, a Jordan block
"""
import itertools
import random

import numpy as np
import sympy as sp
from scipy.linalg import expm, logm

SEED = 20261015
Rat = sp.Rational


def sec(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def rmat(rr, d, lo=-3, hi=3):
    while True:
        A = sp.Matrix(d, d, lambda i, j: rr.randint(lo, hi))
        if A.det() != 0:
            return A


def is_scalar(A):
    return A == A[0, 0] * sp.eye(A.shape[0])


# ================================================================ prop:normalform
sec("prop:normalform  (exact; 5 tokens, fibers Q^3, full causal routing, root 0)")
rr = random.Random(SEED)
n, d, r = 5, 3, 0
routed = [(i, j) for i in range(n) for j in range(n) if j <= i]   # j -> i, causal with diagonal
T = {e: rmat(rr, d) for e in routed}
V = {t: T[(t, t)] for t in range(n)}
CQ = {i: T[(i, r)] for i in range(n)}
CK = {j: V[j].inv() * T[(j, r)] for j in range(n)}
Hhat = {(i, j): CQ[i].inv() * T[(i, j)] * CK[j] for (i, j) in routed}
loop = {(i, j): T[(i, j)] * V[j].inv() * T[(j, r)] * T[(i, r)].inv() for (i, j) in routed}
print("prop:normalform  gauged edge map (C^Q_i)^{-1} T_ij C^K_j equals T_ir^{-1} H_ijr T_ir on "
      "every routed edge: %s"
      % all(Hhat[e] == CQ[e[0]].inv() * loop[e] * CQ[e[0]] for e in routed))
print("prop:normalform  root edges and role bridges become I: %s"
      % all(Hhat[(i, r)] == sp.eye(d) and Hhat[(i, i)] == sp.eye(d) for i in range(n)))
gQ = {t: rmat(rr, d) for t in range(n)}
gK = {t: rmat(rr, d) for t in range(n)}
T2 = {(i, j): gQ[i] * T[(i, j)] * gK[j].inv() for (i, j) in routed}
V2 = {t: T2[(t, t)] for t in range(n)}
CQ2 = {i: T2[(i, r)] for i in range(n)}
CK2 = {j: V2[j].inv() * T2[(j, r)] for j in range(n)}
Hhat2 = {(i, j): CQ2[i].inv() * T2[(i, j)] * CK2[j] for (i, j) in routed}
print("prop:normalform  after random independent gauges g^Q, g^K the transported loops are "
      "g^K_r Hhat (g^K_r)^{-1}, one simultaneous conjugation: %s"
      % all(Hhat2[e] == gK[r] * Hhat[e] * gK[r].inv() for e in routed))
# completeness: rebuild T from Hhat and the gauges
print("prop:normalform  T_ij = C^Q_i Hhat_ij (C^K_j)^{-1} on every routed edge: %s"
      % all(T[(i, j)] == CQ[i] * Hhat[(i, j)] * CK[j].inv() for (i, j) in routed))

# ================================================================ cor:positive
sec("cor:positive  (exact; three causal tokens, fibers Q^2)")
E = {e: sp.eye(2) for e in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]}
E[(3, 2)] = -sp.eye(2)
H321 = E[(3, 2)] * E[(2, 2)].inv() * E[(2, 1)] * E[(3, 1)].inv()
print("cor:positive  T_{3<-2} = -I, every other edge I: H_321 = %s (scalar, negative)" % list(H321))

# ================================================================ prop:headwidth
sec("prop:headwidth  (exact; d = 4, heads of widths 1, 1, 2, 5 causal tokens)")
widths = [1, 1, 2]
dd = sum(widths)
O = rmat(rr, dd)
P = rmat(rr, dd)
nt = 5
routedw = [(i, j) for i in range(nt) for j in range(nt) if j <= i]
alpha = {(h, e): Rat(rr.randint(1, 9), rr.randint(1, 9)) for h in range(len(widths)) for e in routedw}


def Dmat(e):
    blocks = [alpha[(h, e)] * sp.eye(w) for h, w in enumerate(widths)]
    return sp.diag(*blocks)


Ew = {e: O * Dmat(e) * P for e in routedw}
ok = True
for (i, j) in routedw:
    Hl = Ew[(i, j)] * Ew[(j, j)].inv() * Ew[(j, 0)] * Ew[(i, 0)].inv()
    Dl = O.inv() * Hl * O
    diag_ok = Dl == sp.diag(*[Dl[k, k] for k in range(dd)])
    pos_ok = all(Dl[k, k] > 0 for k in range(dd))
    ok = ok and diag_ok and pos_ok
print("prop:headwidth  E_ij = O D_ij P with positive head weights: every loop through token 0 "
      "is O (positive diagonal) O^{-1}: %s" % ok)

# ================================================================ ex:ordinary
sec("ex:ordinary  (exact; the multi-head instances)")
I2 = sp.eye(2)
Om = sp.Matrix([[0, -1], [1, 0]])
Dm = sp.diag(1, 2)


def loops_through_root(Em, toks, root=1):
    out = {}
    for i in toks:
        for j in toks:
            if root < j < i:
                out[(i, j)] = Em[(i, j)] * Em[(j, j)].inv() * Em[(j, root)] * Em[(i, root)].inv()
    return out


def transported(Em, toks, root=1):
    out = {}
    for i in toks:
        for j in toks:
            if root < j < i:
                out[(i, j)] = Em[(i, root)].inv() * Em[(i, j)] * Em[(j, j)].inv() * Em[(j, root)]
    return out


def edges(nt):
    return [(i, j) for i in range(1, nt + 1) for j in range(1, i + 1)]


# rank-one heads diag(1,0), diag(0,1): uniform head and a head with positive weights
w1 = {e: Rat(1, e[0]) for e in edges(3)}
w2 = {(1, 1): Rat(1), (2, 1): Rat(3, 4), (2, 2): Rat(1, 4),
      (3, 1): Rat(1, 6), (3, 2): Rat(2, 3), (3, 3): Rat(1, 6)}
Er = {e: w1[e] * sp.diag(1, 0) + w2[e] * sp.diag(0, 1) for e in edges(3)}
print("ex:ordinary  rank-one heads diag(1,0) (uniform) and diag(0,1) (weights 3/4,1/4; "
      "1/6,2/3,1/6): loop on 2->3 = %s" % list(loops_through_root(Er, range(1, 4))[(3, 2)]))

# two full-width heads I and Omega, three causal tokens
wu = {e: Rat(1, e[0]) for e in edges(3)}
wp = {e: Rat(1) if (e[1] == e[0] - 1 or e == (1, 1)) else Rat(0) for e in edges(3)}
E2 = {e: wu[e] * I2 + wp[e] * Om for e in edges(3)}
L2 = loops_through_root(E2, range(1, 4))
print("ex:ordinary  two heads I, Omega, three causal tokens: edge maps %s"
      % {e: list(E2[e]) for e in E2})
print("ex:ordinary  two heads I, Omega: loop on 2->3 = %s (-5I + 5 Omega)" % list(L2[(3, 2)]))

# three full-width heads on four causal tokens
nt = 4
wu4 = {e: Rat(1, e[0]) for e in edges(nt)}
wp4 = {e: Rat(1) if (e[1] == e[0] - 1 or e == (1, 1)) else Rat(0) for e in edges(nt)}
wf4 = {e: Rat(1) if e[1] == 1 else Rat(0) for e in edges(nt)}
E3 = {e: wu4[e] * I2 + wp4[e] * Om + wf4[e] * Dm for e in edges(nt)}
print("ex:ordinary  three heads I, Omega, D on four causal tokens: all %d edge maps invertible: %s"
      % (len(E3), all(E3[e].det() != 0 for e in E3)))
for e in sorted(E3):
    print("    E_{%d<-%d} = %s" % (e[0], e[1], list(E3[e])))
L3 = loops_through_root(E3, range(1, nt + 1))
Th3 = transported(E3, range(1, nt + 1))
for e in sorted(Th3):
    print("ex:ordinary  edge %d->%d: loop H_{%d%d1} = %s; transported loop T_{%d<-1}^{-1} H T_{%d<-1} = %s"
          % (e[1], e[0], e[0], e[1], list(L3[e]), e[0], e[0], list(Th3[e])))
keys = sorted(Th3)
for a, b in itertools.combinations(keys, 2):
    C = Th3[a] * Th3[b] - Th3[b] * Th3[a]
    print("ex:ordinary  det[Hhat_%s, Hhat_%s] = %s" % (a, b, C.det()))
# common eigenvector over C: two 2x2 matrices share one iff det of the commutator is 0
lam = sp.symbols("lam")
print("ex:ordinary  characteristic polynomials: %s"
      % [sp.factor((Th3[k] - lam * I2).det()) for k in keys])
# the conclusion persists for nearby weights: det[,] is a continuous function of the weights

# ================================================================ two-heads
sec("two-heads  (exact; two heads with M_1 invertible: transported loops commute)")
for trial in range(3):
    M1 = rmat(rr, 3)
    M2 = rmat(rr, 3)
    nt = 5
    a1 = {e: Rat(rr.randint(1, 9), 10) for e in edges(nt)}
    a2 = {e: Rat(rr.randint(1, 9), 10) for e in edges(nt)}
    Ex = {e: a1[e] * M1 + a2[e] * M2 for e in edges(nt)}
    if any(Ex[e].det() == 0 for e in Ex):
        continue
    Th = transported(Ex, range(1, nt + 1))
    comm = all((Th[a] * Th[b] - Th[b] * Th[a]) == sp.zeros(3, 3)
               for a, b in itertools.combinations(sorted(Th), 2))
    print("two-heads  trial %d: random 3x3 M_1, M_2, 5 causal tokens, %d transported loops, "
          "pairwise commuting: %s" % (trial, len(Th), comm))

# ================================================================ cor:quartic-proj
sec("cor:quartic-proj  (symbolic)")
e = sp.symbols("e", positive=True)
dsym = 3
Z = sp.Matrix(dsym, dsym, lambda i, j: sp.Symbol("z%d%d" % (i, j)))
Y = sp.Matrix(dsym, dsym, lambda i, j: sp.Symbol("y%d%d" % (i, j)))
H = sp.eye(dsym) + e**2 * Z + e**4 * Y


def fro2(A):
    return sum(x**2 for x in A)


Pi0 = H - (H.trace() / dsym) * sp.eye(dsym)
q = fro2(Pi0) / (2 * fro2(H))
lead = sp.series(q, e, 0, 6).removeO()
Pz = Z - (Z.trace() / dsym) * sp.eye(dsym)
print("cor:quartic-proj  series of q(H) through e^5 minus e^4 ||Pi_0 Z||^2 / (2d), d = 3: %s"
      % sp.simplify(lead - e**4 * fro2(Pz) / (2 * dsym)))
cI = sp.symbols("c", nonzero=True)
print("cor:quartic-proj  q(cH) - q(H) = %s" % sp.simplify(
    fro2(cI * H - ((cI * H).trace() / dsym) * sp.eye(dsym)) / (2 * fro2(cI * H)) - q))

# ================================================================ sec:sym3-frames
sec("sec:sym3-frames  (exact)")
Bm = sp.eye(2)
Pm = sp.eye(2)
Qm = Om
print("sec:sym3-frames  B = I, P = I, Q = Omega: P^T B Q = %s (antisymmetric)" % list(Pm.T * Bm * Qm))
xv = sp.Matrix(sp.symbols("x1 x2"))
yv = sp.Matrix(sp.symbols("y1 y2"))
print("sec:sym3-frames  x^T B (Q y) - x^T (P^T B Q) y = %s"
      % sp.simplify((xv.T * Bm * (Qm * yv) - xv.T * (Pm.T * Bm * Qm) * yv)[0]))

# ================================================================ prop:roleleading-pq
sec("prop:roleleading-pq  (double precision)")
rng = np.random.default_rng(SEED)
dw, dx = 3, 2
bt = rng.standard_normal((dx, dx, dw, dw))
pt = rng.standard_normal((dx, dw, dw))
qt = rng.standard_normal((dx, dw, dw))
ct = rng.standard_normal((dx, dx, dw, dw))
xs = rng.standard_normal((3, dx))
ys = rng.standard_normal((3, dx))


def bil(Tn, x, y):
    return np.einsum("a,b,abij->ij", x, y, Tn)


def lin(Tn, x):
    return np.einsum("a,aij->ij", x, Tn)


def Teps(eps, x, y):
    return expm(eps**2 * (bil(bt, x, y) + lin(pt, x) + lin(qt, y)) + eps**4 * bil(ct, x, y))


prev = None
for eps in [0.2, 0.1, 0.05, 0.025]:
    i, j, k = 0, 1, 2
    Hl = Teps(eps, xs[i], ys[j]) @ np.linalg.inv(Teps(eps, xs[j], ys[j])) @ \
        Teps(eps, xs[j], ys[k]) @ np.linalg.inv(Teps(eps, xs[i], ys[k]))
    res = np.linalg.norm(logm(Hl).real - eps**2 * bil(bt, xs[i] - xs[j], ys[j] - ys[k])) / eps**4
    print("prop:roleleading-pq  eps = %.4f: ||log H - eps^2 b(x_i - x_j, y_j - y_k)|| / eps^4 = %.4f"
          % (eps, res))

# ================================================================ two-heads-r6
sec("two-heads-r6  (exact; added 2026-12-22)")
rr6 = random.Random(20261222)


def rank2(rr):
    while True:
        A = sp.Matrix(3, 2, lambda i, j: rr.randint(-3, 3)) * sp.Matrix(2, 3, lambda i, j: rr.randint(-3, 3))
        if A.rank() == 2:
            return A


for trial in range(3):
    while True:
        M1, M2 = rank2(rr6), rank2(rr6)
        Ex = {e6: Rat(rr6.randint(1, 9), 10) * M1 + Rat(rr6.randint(1, 9), 10) * M2 for e6 in edges(5)}
        if all(Ex[e6].det() != 0 for e6 in Ex):
            break
    Th = transported(Ex, range(1, 6))
    print("two-heads-r6  trial %d: 3x3 M_1, M_2 of rank 2, %d transported loops, some not scalar: %s, "
          "pairwise commuting: %s"
          % (trial, len(Th), any(not is_scalar(Th[a]) for a in Th),
             all(Th[a] * Th[b] == Th[b] * Th[a] for a, b in itertools.combinations(sorted(Th), 2))))
N2 = sp.Matrix([[0, 1], [0, 0]])
Ex = {(i, j): Rat(1, i) * sp.eye(2) + (N2 if j == i - 1 or i == j == 1 else sp.zeros(2, 2))
      for (i, j) in edges(3)}
Th = transported(Ex, range(1, 4))
print("two-heads-r6  heads I, N: all six edge maps invertible: %s; loop on 2->3 = %s; diagonalizable: %s"
      % (all(Ex[e6].det() != 0 for e6 in Ex), list(Th[(3, 2)]), Th[(3, 2)].is_diagonalizable()))
