#!/usr/bin/env python3
"""general_bundle_checks.py --- carrier-free checks for "When is operator-valued
attention more than scalar attention?".

Run from this directory:  python general_bundle_checks.py
(saved run: general_bundle_checks_output.txt).  Standard library and numpy only.

Every statement of the note's curvature and gauge sections is a statement about
linear maps between fibers attached to tokens, with no algebra on the fibers.
This script checks them in that generality, on random maps that come from no
carrier at all.  Two kinds of check are used, and each printed line says which:

  exact   rational arithmetic (fractions.Fraction) on random integer or rational
          matrices; the printed residual is an exact rational number, 0 when the
          identity holds;
  float   double precision, with a printed relative residual or a printed ratio;
          used where a matrix exponential or logarithm is involved.

Rows, in order (each printed line starts with the row label):
  blem:cochain         rho = F u_k on a bundle with fibers of dimensions 2,3,4,5 and
                       arbitrary (rectangular, possibly singular) edge maps
  prop:gaugereduction  flat reciprocal family -> C_i C_j^{-1} rebuilt from path
                       products; scalar attention after the gauge change
  rem:simplyconnected  the two counterexamples: an unfilled 4-cycle with nontrivial
                       loop product, and the two-vertex non-reciprocal family
  thm:starflat         (1) => (2) => (3) on a family built from star flatness alone,
                       on a sparse routed token set; the gauge change to scalar
                       attention; (2) => (1) on a family built from vertex maps; a
                       one-edge perturbation that breaks (1) and the factorization
  rem:starroot         the single-fiber loop on the same role-flat family is not I
  ex:ordinary          one-head attention with a constant value map is role-complete
                       flat (and single-fiber curved); a two-head mixture is not flat
  cor:starproj         the projective form: scalar head maps give scalar loops that are
                       not I; mu_ij C^Q_i (C^K_j)^{-1} gives scalar loops and is rebuilt
                       from them; the two-head mixtures have non-scalar loops
  blem:roledouble      bi-gauge covariance of the role-complete loop; drift of the
                       collapsed single-fiber loop under the same gauges
  blem:vertexgauge     F^E = G_i F^B G_k^{-1}, H^E = G_i H^B G_i^{-1}; flat stays flat
  prop:leftonly        F = G_i B_ij (I - G_j) B_jk on a flat family; nonzero
  rem:leftonlyrole     the role-complete loop of the left-only family is
                       G_i H^QK(B) G_i^{-1}: identity on a flat family
  prop:degen           rho^sigma = F sigma_k - sigma_ij; = -sigma_ij when flat
  prop:roleleading     log H^QK - eps^2 b(x_i - x_j, y_j - y_k) = O(eps^4) for
                       T_eps(x,y) = exp(eps^2 b(x,y) + eps^4 c(x,y)), b, c random
  cor:quartic          (1/2)||I - H||^2 against (1/2) eps^4 ||Z_2||^2
  cor:basetwist        the base / role-twist split of the triangle tensor
Seeds: random.Random(20261014) for the exact rows, numpy default_rng(20261014) for
the floating-point rows; each section re-seeds.
"""
import itertools
import random
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.linalg import expm, logm

SEED = 20261014
T0 = time.perf_counter()


def sec(title):
    print("\n== %s ==  (t = %.1f s)" % (title, time.perf_counter() - T0))


# ------------------------------------------------------------ exact matrices
def zeros(r, c):
    return [[Fr(0)] * c for _ in range(r)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = Fr(1)
    return M


def mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Fr(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def mv(A, x):
    return [sum((A[i][k] * x[k] for k in range(len(x))), Fr(0)) for i in range(len(A))]


def sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def vsub(x, y):
    return [a - b for a, b in zip(x, y)]


def vadd(x, y):
    return [a + b for a, b in zip(x, y)]


def smul(s, A):
    return [[s * a for a in r] for r in A]


def maxabs(A):
    if A and isinstance(A[0], list):
        return max(abs(a) for r in A for a in r)
    return max(abs(a) for a in A)


def inv(A):
    """Gauss-Jordan inverse over Q; raises if singular."""
    n = len(A)
    M = [list(r) + e for r, e in zip(A, eye(n))]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [a / pv for a in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]


def rint_mat(rr, r, c, lo=-3, hi=3):
    return [[Fr(rr.randint(lo, hi)) for _ in range(c)] for _ in range(r)]


def rinv_mat(rr, n):
    """A random invertible rational matrix: unit lower times unit upper times diagonal."""
    L, U = eye(n), eye(n)
    for i in range(n):
        for j in range(i):
            L[i][j] = Fr(rr.randint(-2, 2))
            U[j][i] = Fr(rr.randint(-2, 2))
    D = eye(n)
    for i in range(n):
        D[i][i] = Fr(rr.choice([1, 2, 3, -1, -2]), rr.choice([1, 2, 3]))
    return mul(mul(L, D), U)


def rvec(rr, n):
    return [Fr(rr.randint(-4, 4), rr.randint(1, 3)) for _ in range(n)]


# ================================================================ blem:cochain
sec("blem:cochain  (exact; fibers of dimensions 2, 3, 4, 5)")
rr = random.Random(SEED)
dims = [2, 3, 4, 5]
n = len(dims)
worst, nz = Fr(0), 0
T = {(i, j): rint_mat(rr, dims[i], dims[j]) for i in range(n) for j in range(n)}
u = [rvec(rr, d) for d in dims]
ranks_sing = 0
for i, j, k in itertools.permutations(range(n), 3):
    d = lambda a, b: vsub(mv(T[(a, b)], u[b]), u[a])           # noqa: E731
    rho = vsub(vsub(d(i, k), d(i, j)), mv(T[(i, j)], d(j, k)))
    F = sub(T[(i, k)], mul(T[(i, j)], T[(j, k)]))
    worst = max(worst, maxabs(vsub(rho, mv(F, u[k]))))
    nz += maxabs(F) != 0
print("blem:cochain  rectangular integer edge maps W_j -> W_i, 4 tokens, all 24 ordered "
      "triples: max |rho - F u_k| = %s (exact); triples with F != 0: %d of 24" % (worst, nz))
# a singular family: every edge map of rank one
Ts = {(i, j): mul([[Fr(rr.randint(-2, 2))] for _ in range(dims[i])],
                  [[Fr(rr.randint(-2, 2)) for _ in range(dims[j])]])
      for i in range(n) for j in range(n)}
worst = Fr(0)
for i, j, k in itertools.permutations(range(n), 3):
    d = lambda a, b: vsub(mv(Ts[(a, b)], u[b]), u[a])          # noqa: E731
    rho = vsub(vsub(d(i, k), d(i, j)), mv(Ts[(i, j)], d(j, k)))
    F = sub(Ts[(i, k)], mul(Ts[(i, j)], Ts[(j, k)]))
    worst = max(worst, maxabs(vsub(rho, mv(F, u[k]))))
print("blem:cochain  rank-one edge maps (no invertibility), same tokens: "
      "max |rho - F u_k| = %s (exact)" % worst)


# ========================================================= prop:gaugereduction
sec("prop:gaugereduction  (exact; complete directed graph, 5 tokens, fibers Q^4)")
rr = random.Random(SEED)
n, d = 5, 4
C = [rinv_mat(rr, d) for _ in range(n)]
Ci = [inv(c) for c in C]
T = {(i, j): mul(C[i], Ci[j]) for i in range(n) for j in range(n) if i != j}
recip = max(maxabs(sub(mul(T[(j, i)], T[(i, j)]), eye(d))) for (i, j) in T)
flat = max(maxabs(sub(T[(i, k)], mul(T[(i, j)], T[(j, k)])))
           for i, j, k in itertools.permutations(range(n), 3))
# rebuild C from path products along the path 0 -> 1 -> ... -> 4, root 0, C_0 = I
Cr = [eye(d)]
for i in range(1, n):
    Cr.append(mul(T[(i, i - 1)], Cr[i - 1]))
Cri = [inv(c) for c in Cr]
rec = max(maxabs(sub(T[(i, j)], mul(Cr[i], Cri[j]))) for (i, j) in T)
al = [[Fr(rr.randint(1, 5)) for _ in range(n)] for _ in range(n)]
al = [[a / sum(r) for a in r] for r in al]
w = [rvec(rr, d) for _ in range(n)]
att = Fr(0)
for i in range(n):
    y = [Fr(0)] * d
    for j in range(n):
        y = vadd(y, [al[i][j] * t for t in mv(T[(i, j)] if i != j else eye(d), w[j])])
    lhs = mv(Cri[i], y)
    rhs = [Fr(0)] * d
    for j in range(n):
        rhs = vadd(rhs, [al[i][j] * t for t in mv(Cri[j], w[j])])
    att = max(att, maxabs(vsub(lhs, rhs)))
print("prop:gaugereduction  T = C_i C_j^{-1}, C_i random invertible over Q: reciprocity "
      "max |T_ji T_ij - I| = %s; flatness max |F_ijk| = %s (exact)" % (recip, flat))
print("prop:gaugereduction  C_i rebuilt from path products along a spanning path: "
      "max |T_ij - C_i C_j^{-1}| = %s; scalar attention after the gauge change, "
      "max |C_i^{-1} y_i - sum_j alpha_ij C_j^{-1} w_j| = %s (exact)" % (rec, att))


# ======================================================= rem:simplyconnected
sec("rem:simplyconnected  (exact counterexamples)")
rr = random.Random(SEED)
d = 3
A4 = [rinv_mat(rr, d) for _ in range(3)]
# routed 4-cycle 0 -> 1 -> 2 -> 3 -> 0, reciprocal, no 2-cells: choose T_{i+1<-i}
cyc = {(1, 0): A4[0], (2, 1): A4[1], (3, 2): A4[2]}
# make the loop product a fixed nontrivial rotation-like matrix R
R = [[Fr(0), Fr(-1), Fr(0)], [Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(1)]]
cyc[(0, 3)] = mul(R, inv(mul(cyc[(3, 2)], mul(cyc[(2, 1)], cyc[(1, 0)]))))
loop = mul(cyc[(0, 3)], mul(cyc[(3, 2)], mul(cyc[(2, 1)], cyc[(1, 0)])))
print("rem:simplyconnected  unfilled routed 4-cycle, reciprocal invertible maps, no "
      "routed triangle: loop product minus I has max entry %s (nonzero), so the family "
      "is not of the form C_i C_j^{-1}, whose loop products are all I" % maxabs(sub(loop, eye(d))))
Am = rinv_mat(rr, d)
# two vertices r, j:  T_{r<-j} = A, T_{j<-r} = I.  A coboundary has T_{r<-j} T_{j<-r} = I.
print("rem:simplyconnected  two vertices, T_{r<-j} = A, T_{j<-r} = I, A random invertible: "
      "T_{r<-j} T_{j<-r} - I has max entry %s (nonzero), so the vacuously flat family is "
      "not a coboundary" % maxabs(sub(mul(Am, eye(d)), eye(d))))


# ================================================================= thm:starflat
sec("thm:starflat  (exact; 7 tokens, fibers Q^4, sparse routing)")
rr = random.Random(SEED)
n, d, r = 7, 4, 0
# routing: every token routed to itself; the root r routed as a source to every
# token; a sparse random set of further edges j -> i
routed = {(i, i) for i in range(n)} | {(i, r) for i in range(n)}
for i in range(n):
    for j in range(n):
        if i != j and j != r and rr.random() < 0.45:
            routed.add((i, j))
tri = [(i, j, k) for i in range(n) for j in range(n) for k in range(n)
       if (i, j) in routed and (j, k) in routed and (i, k) in routed]
print("thm:starflat  routing: %d routed edges of %d possible (self-edges and root edges "
      "included); %d routed triangles (i,j,k) with j->i, k->j, k->i routed"
      % (len(routed), n * n, len(tri)))

# (1) => (2) => (3): choose the root edges T_{iQ<-rK} and the role bridges V_j freely,
# then define every other routed edge from star flatness H_{ijr} = I alone.
Tr = {i: rinv_mat(rr, d) for i in range(n)}          # T_{iQ <- rK}
Vb = {j: rinv_mat(rr, d) for j in range(n)}          # V_j = T_{jQ <- jK}
Vb[r] = Tr[r]
Tri = {i: inv(Tr[i]) for i in range(n)}
Vbi = {j: inv(Vb[j]) for j in range(n)}
T = {}
for (i, j) in routed:
    if i == j:
        T[(i, j)] = Vb[i]
    elif j == r:
        T[(i, j)] = Tr[i]
    else:
        T[(i, j)] = mul(Tr[i], mul(Tri[j], Vb[j]))     # forced by H_{ijr} = I


def Hqk(T, i, j, k):
    return mul(T[(i, j)], mul(inv(T[(j, j)]), mul(T[(j, k)], inv(T[(i, k)]))))


h1 = max(maxabs(sub(Hqk(T, i, j, r), eye(d))) for (i, j) in routed)
CQ = {i: T[(i, r)] for i in range(n)}
CK = {j: mul(inv(T[(j, j)]), T[(j, r)]) for j in range(n)}
CKi = {j: inv(CK[j]) for j in range(n)}
h2 = max(maxabs(sub(T[(i, j)], mul(CQ[i], CKi[j]))) for (i, j) in routed)
h3 = max(maxabs(sub(Hqk(T, i, j, k), eye(d))) for (i, j, k) in tri)
print("thm:starflat  (1) holds by construction: max |H^QK_ijr - I| over routed edges = %s"
      % h1)
print("thm:starflat  (1) => (2): with C^Q_i = T_{iQ<-rK}, C^K_j = V_j^{-1} T_{jQ<-rK}, "
      "max |T_{iQ<-jK} - C^Q_i (C^K_j)^{-1}| over routed edges = %s (exact)" % h2)
print("thm:starflat  (2) => (3): max |H^QK_ijk - I| over all %d routed triangles = %s (exact)"
      % (len(tri), h3))
al = {i: {j: Fr(rr.randint(1, 5)) for j in range(n) if (i, j) in routed} for i in range(n)}
al = {i: {j: a / sum(row.values()) for j, a in row.items()} for i, row in al.items()}
w = [rvec(rr, d) for _ in range(n)]
att = Fr(0)
for i in range(n):
    y = [Fr(0)] * d
    rhs = [Fr(0)] * d
    for j, a in al[i].items():
        y = vadd(y, [a * t for t in mv(T[(i, j)], w[j])])
        rhs = vadd(rhs, [a * t for t in mv(CKi[j], w[j])])
    att = max(att, maxabs(vsub(mv(inv(CQ[i]), y), rhs)))
print("thm:starflat  scalar attention in the root key fiber after the gauge change: "
      "max |(C^Q_i)^{-1} y_i - sum_j alpha_ij (C^K_j)^{-1} w_j| = %s (exact)" % att)

# (2) => (1) and (3) on a family built from independent vertex maps
CQ2 = {i: rinv_mat(rr, d) for i in range(n)}
CK2 = {j: rinv_mat(rr, d) for j in range(n)}
T2 = {(i, j): mul(CQ2[i], inv(CK2[j])) for (i, j) in routed}
h1b = max(maxabs(sub(Hqk(T2, i, j, r), eye(d))) for (i, j) in routed)
h3b = max(maxabs(sub(Hqk(T2, i, j, k), eye(d))) for (i, j, k) in tri)
print("thm:starflat  (2) => (1), (3): T = C^Q_i (C^K_j)^{-1} from independent random "
      "vertex maps: max |H^QK_ijr - I| = %s; max |H^QK_ijk - I| = %s (exact)" % (h1b, h3b))

# breaking one non-root, non-self edge breaks (1) at that edge and the factorization
e0 = next((i, j) for (i, j) in sorted(routed) if i != j and j != r)
Tb = dict(T)
P = eye(d)
P[0][1] = Fr(1)
Tb[e0] = mul(T[e0], P)
br1 = maxabs(sub(Hqk(Tb, e0[0], e0[1], r), eye(d)))
CQb = {i: Tb[(i, r)] for i in range(n)}
CKb = {j: mul(inv(Tb[(j, j)]), Tb[(j, r)]) for j in range(n)}
br2 = maxabs(sub(Tb[e0], mul(CQb[e0[0]], inv(CKb[e0[1]]))))
print("thm:starflat  one edge %s -> %s multiplied by a shear: |H^QK_ijr - I| at that edge "
      "= %s and the factorization residual there = %s (both nonzero)"
      % (e0[1], e0[0], br1, br2))

# ================================================================ rem:starroot
sec("rem:starroot  (exact; the single-fiber loop on the role-flat family above)")
sf = max(maxabs(sub(mul(T[(i, j)], mul(T[(j, k)], inv(T[(i, k)]))), eye(d)))
         for (i, j, k) in tri if len({i, j, k}) == 3)
ntri3 = sum(1 for (i, j, k) in tri if len({i, j, k}) == 3)
print("rem:starroot  role-flat family of thm:starflat: max |T_ij T_jk T_ik^{-1} - I| over "
      "the %d routed triangles of distinct tokens = %s (nonzero: the collapsed loop "
      "reports curvature that independent query and key gauges remove)" % (ntri3, sf))


# ================================================================= ex:ordinary
sec("ex:ordinary  (exact; 5 tokens, fibers Q^4, every token routed to every token)")
rr = random.Random(SEED + 1)
n, d, r = 5, 4, 0
M = rinv_mat(rr, d)
Tc = {(i, j): M for i in range(n) for j in range(n)}
hc = max(maxabs(sub(Hqk(Tc, i, j, k), eye(d))) for i, j, k in itertools.product(range(n), repeat=3))
fc = maxabs(sub(M, mul(M, M)))
print("ex:ordinary  one head, constant invertible value map M: max |H^QK_ijk - I| over all "
      "125 triangles = %s (exact); single-fiber F_ijk = M - M^2 has max entry %s" % (hc, fc))
M2 = rinv_mat(rr, d)
a = {(i, j): Fr(rr.randint(1, 9), 10) for i in range(n) for j in range(n)}
Tm = {(i, j): sub(smul(a[(i, j)], M), smul(a[(i, j)] - 1, M2)) for (i, j) in a}
hm = max(maxabs(sub(Hqk(Tm, i, j, r), eye(d))) for i in range(n) for j in range(n))
print("ex:ordinary  two heads, T_ij = a_ij M_1 + (1 - a_ij) M_2 with rational head weights "
      "a_ij in (0,1): max |H^QK_ijr - I| over routed edges = %s (nonzero: this mixture is "
      "not removable by query and key gauges)" % hm)

# The explicit instance printed in ex:ordinary: three causal tokens, fibers Q^2, a uniform
# head with M_1 = I and a previous-token head with M_2 = J (rotation by a right angle).
I2 = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]
J2 = [[Fr(0), Fr(-1)], [Fr(1), Fr(0)]]
w_uni = {(1, 1): Fr(1), (2, 1): Fr(1, 2), (2, 2): Fr(1, 2), (3, 1): Fr(1, 3), (3, 2): Fr(1, 3), (3, 3): Fr(1, 3)}
w_prev = {(1, 1): Fr(1), (2, 1): Fr(1), (2, 2): Fr(0), (3, 1): Fr(0), (3, 2): Fr(1), (3, 3): Fr(0)}
E2 = {e: sub(smul(w_uni[e], I2), smul(-w_prev[e], J2)) for e in w_uni}
loops = {(i, j): mul(mul(mul(E2[(i, j)], inv(E2[(j, j)])), E2[(j, 1)]), inv(E2[(i, 1)])) for (i, j) in w_uni}
print("ex:ordinary  uniform head (M_1 = I) + previous-token head (M_2 = J), 3 causal tokens: "
      "role-complete loop through token 1 on edge 2->3 = %s (expected [[-5,-5],[5,-5]] = -5I+5J, "
      "not scalar); every other loop through token 1 = I: %s"
      % ([[str(x) for x in row] for row in loops[(3, 2)]],
         all(loops[e] == I2 for e in loops if e != (3, 2))))


# ============================================================== cor:starproj
sec("cor:starproj  (exact; the projective form, 5 tokens, fibers Q^4)")


def scalar_part(A):
    """The scalar c with A = c I, or None when A is not a scalar matrix."""
    c = A[0][0]
    return c if A == smul(c, eye(len(A))) else None


# Heads with scalar value maps M_1 = I, M_2 = 2I: edge maps c_ij I, loops scalar but not I.
c = {(i, j): a[(i, j)] + 2 * (1 - a[(i, j)]) for (i, j) in a}
Tsc = {e: smul(c[e], eye(d)) for e in c}
sc_loops = [Hqk(Tsc, i, j, r) for i in range(n) for j in range(n)]
print("cor:starproj  heads M_1 = I, M_2 = 2I with the same random weights: max |H^QK_ijr - I| "
      "= %s (not removable with these weights), every loop a scalar multiple of I: %s "
      "(scalar attention with reweighted logits)"
      % (max(maxabs(sub(Hh, eye(d))) for Hh in sc_loops),
         all(scalar_part(Hh) is not None for Hh in sc_loops)))
# (2) => (3): T_ij = mu_ij C^Q_i (C^K_j)^{-1} gives scalar loops mu_ij mu_jk / (mu_jj mu_ik).
CQp = {i: rinv_mat(rr, d) for i in range(n)}
CKp = {j: rinv_mat(rr, d) for j in range(n)}
mu = {(i, j): Fr(rr.choice([-1, 1]) * rr.randint(1, 9), rr.randint(1, 9))
      for i in range(n) for j in range(n)}
Tp = {(i, j): smul(mu[(i, j)], mul(CQp[i], inv(CKp[j]))) for (i, j) in mu}
ok23 = all(Hqk(Tp, i, j, k) == smul(mu[(i, j)] * mu[(j, k)] / (mu[(j, j)] * mu[(i, k)]), eye(d))
           for i in range(n) for j in range(n) for k in range(n))
# (1) => (2): rebuild mu and the gauges from the loops through the root.
CQr = {i: Tp[(i, r)] for i in range(n)}
CKr = {j: mul(inv(Tp[(j, j)]), Tp[(j, r)]) for j in range(n)}
ok12 = all(Tp[(i, j)] == smul(scalar_part(Hqk(Tp, i, j, r)), mul(CQr[i], inv(CKr[j])))
           for i in range(n) for j in range(n))
print("cor:starproj  family mu_ij C^Q_i (C^K_j)^{-1} with random signed rational mu: every "
      "triangle loop = mu_ij mu_jk / (mu_jj mu_ik) I: %s; rebuilt as "
      "(scalar of H_ijr) T_ir T_jr^{-1} V_j on every edge: %s" % (ok23, ok12))
print("cor:starproj  the two-head mixture above (M_2 random): some loop through the root "
      "is not a scalar matrix: %s; the printed J instance, loop on 2->3 not scalar: %s"
      % (any(scalar_part(Hqk(Tm, i, j, r)) is None for i in range(n) for j in range(n)),
         scalar_part(loops[(3, 2)]) is None))


# ============================================================== blem:roledouble
sec("blem:roledouble  (float; 5 tokens, fibers R^6, random maps and gauges)")
rng = np.random.default_rng(SEED)
n, d = 5, 6
Tf = {(i, j): rng.standard_normal((d, d)) + 2.0 * np.eye(d) for i in range(n) for j in range(n)}
gQ = [rng.standard_normal((d, d)) + 2.0 * np.eye(d) for _ in range(n)]
gK = [rng.standard_normal((d, d)) + 2.0 * np.eye(d) for _ in range(n)]
Tg = {(i, j): gQ[i] @ Tf[(i, j)] @ np.linalg.inv(gK[j]) for (i, j) in Tf}


def Hf(T, i, j, k):
    return T[(i, j)] @ np.linalg.inv(T[(j, j)]) @ T[(j, k)] @ np.linalg.inv(T[(i, k)])


def Sf(T, i, j, k):
    return T[(i, j)] @ T[(j, k)] @ np.linalg.inv(T[(i, k)])


cov = drift = cls = 0.0
for i, j, k in itertools.permutations(range(n), 3):
    H0, H1 = Hf(Tf, i, j, k), Hf(Tg, i, j, k)
    pred = gQ[i] @ H0 @ np.linalg.inv(gQ[i])
    cov = max(cov, np.linalg.norm(H1 - pred) / np.linalg.norm(H1))
    cls = max(cls, max(abs(np.trace(np.linalg.matrix_power(H1, m))
                           - np.trace(np.linalg.matrix_power(H0, m)))
                       / abs(np.trace(np.linalg.matrix_power(H0, m))) for m in (1, 2, 3)))
    S0, S1 = Sf(Tf, i, j, k), Sf(Tg, i, j, k)
    drift = max(drift, abs(np.trace(S1) - np.trace(S0)) / abs(np.trace(S0)))
print("blem:roledouble  60 ordered triples: max ||H^QK(gauged) - g^Q_i H^QK (g^Q_i)^{-1}||"
      "/||H^QK|| = %.1e; max relative change of tr (H^QK)^m, m <= 3: %.1e" % (cov, cls))
print("blem:roledouble  collapsed loop T_ij T_jk T_ik^{-1} under the same gauges: max "
      "relative change of its trace = %.3g (not a class-function invariant)" % drift)


# ============================================================== blem:vertexgauge
sec("blem:vertexgauge  (exact; 4 tokens, fibers Q^4)")
rr = random.Random(SEED)
n, d = 4, 4
B = {(i, j): rinv_mat(rr, d) for i in range(n) for j in range(n)}
G = [rinv_mat(rr, d) for _ in range(n)]
Gi_ = [inv(g) for g in G]
Ev = {(i, j): mul(G[i], mul(B[(i, j)], Gi_[j])) for (i, j) in B}
rF = rH = Fr(0)
nzB = 0
for i, j, k in itertools.permutations(range(n), 3):
    FB = sub(B[(i, k)], mul(B[(i, j)], B[(j, k)]))
    FE = sub(Ev[(i, k)], mul(Ev[(i, j)], Ev[(j, k)]))
    nzB += maxabs(FB) != 0
    rF = max(rF, maxabs(sub(FE, mul(G[i], mul(FB, Gi_[k])))))
    HB = mul(B[(i, j)], mul(B[(j, k)], inv(B[(i, k)])))
    HE = mul(Ev[(i, j)], mul(Ev[(j, k)], inv(Ev[(i, k)])))
    rH = max(rH, maxabs(sub(HE, mul(G[i], mul(HB, Gi_[i])))))
print("blem:vertexgauge  random invertible B (curved on %d of 24 triples) and G: "
      "max |F^E - G_i F^B G_k^{-1}| = %s; max |H^E - G_i H^B G_i^{-1}| = %s (exact)"
      % (nzB, rF, rH))
C = [rinv_mat(rr, d) for _ in range(n)]
Bf = {(i, j): mul(C[i], inv(C[j])) for i in range(n) for j in range(n)}
Ef = {(i, j): mul(G[i], mul(Bf[(i, j)], Gi_[j])) for (i, j) in Bf}
fl = max(maxabs(sub(Ef[(i, k)], mul(Ef[(i, j)], Ef[(j, k)])))
         for i, j, k in itertools.permutations(range(n), 3))
print("blem:vertexgauge  flat B = C_i C_j^{-1}: after the vertex gauge, max |F^E| = %s (exact)"
      % fl)


# ================================================================= prop:leftonly
sec("prop:leftonly  (exact; the same flat family and gauges)")
Bl = {(i, j): mul(G[i], Bf[(i, j)]) for (i, j) in Bf}
rfac = Fr(0)
nzl = 0
for i, j, k in itertools.permutations(range(n), 3):
    Fl = sub(Bl[(i, k)], mul(Bl[(i, j)], Bl[(j, k)]))
    pred = mul(G[i], mul(Bf[(i, j)], mul(sub(eye(d), G[j]), Bf[(j, k)])))
    rfac = max(rfac, maxabs(sub(Fl, pred)))
    nzl += maxabs(Fl) != 0
print("prop:leftonly  left-only G_i B_ij on a flat B: max |F - G_i B_ij (I - G_j) B_jk| = %s "
      "(exact); F != 0 on %d of 24 triples (every G_j != I)" % (rfac, nzl))

sec("rem:leftonlyrole  (exact; the left-only family read with query and key roles)")
# role-doubled reading: T_{iQ<-jK} = G_i B_ij, role bridge V_j = G_j B_jj
rl = max(maxabs(sub(Hqk(Bl, i, j, k), eye(d))) for i, j, k in itertools.permutations(range(n), 3))
rc = Fr(0)
for i, j, k in itertools.permutations(range(n), 3):
    BlC = {(a, b): mul(G[a], B[(a, b)]) for (a, b) in B}
    rc = max(rc, maxabs(sub(Hqk(BlC, i, j, k), mul(G[i], mul(Hqk(B, i, j, k), Gi_[i])))))
print("rem:leftonlyrole  flat B: max |H^QK_ijk - I| for the left-only family = %s (exact): "
      "role-complete flat although single-fiber curved" % rl)
print("rem:leftonlyrole  curved B: max |H^QK(G_i B_ij) - G_i H^QK(B) G_i^{-1}| = %s (exact)"
      % rc)


# ================================================================== prop:degen
sec("prop:degen  (exact; 4 tokens, fibers Q^4)")
rr = random.Random(SEED)
n, d = 4, 4
C = [rinv_mat(rr, d) for _ in range(n)]
Tfl = {(i, j): mul(C[i], inv(C[j])) for i in range(n) for j in range(n)}
Tcv = {(i, j): rinv_mat(rr, d) for i in range(n) for j in range(n)}
sg = [rvec(rr, d) for _ in range(n)]
for nm, Tm in (("flat T = C_i C_j^{-1}", Tfl), ("random invertible T", Tcv)):
    rg, rf = Fr(0), Fr(0)
    for i, j, k in itertools.permutations(range(n), 3):
        s_ = lambda a, b: mv(Tm[(a, b)], sg[b])               # noqa: E731
        rs = vsub(vsub(s_(i, k), s_(i, j)), mv(Tm[(i, j)], s_(j, k)))
        Fk = sub(Tm[(i, k)], mul(Tm[(i, j)], Tm[(j, k)]))
        rg = max(rg, maxabs(vsub(rs, vsub(mv(Fk, sg[k]), s_(i, j)))))
        rf = max(rf, maxabs(vadd(rs, s_(i, j))))
    print("prop:degen  %s, 24 triples: max |rho^sigma - (F sigma_k - sigma_ij)| = %s; "
          "max |rho^sigma + sigma_ij| = %s" % (nm, rg, rf))


# ============================================================ prop:roleleading
sec("prop:roleleading and cor:quartic  (float; fibers R^4, token encodings in R^3)")
rng = np.random.default_rng(SEED)
dd, m = 4, 3
Bt = rng.standard_normal((m, m, dd, dd))      # b(x, y) = sum_ab x_a y_b Bt[a, b]
Ct = rng.standard_normal((m, m, dd, dd))      # c(x, y), the O(eps^4) part of log T


def bl(Tens, x, y):
    return np.einsum("a,b,abij->ij", x, y, Tens)


xs = [rng.standard_normal(m) for _ in range(3)]
ys = [rng.standard_normal(m) for _ in range(3)]
i, j, k = 0, 1, 2
lead = bl(Bt, xs[i] - xs[j], ys[j] - ys[k])
print("prop:roleleading  T_eps(x, y) = exp(eps^2 b(x,y) + eps^4 c(x,y)), b and c random "
      "bilinear R^3 x R^3 -> gl(4); one triangle; ||b(x_i - x_j, y_j - y_k)|| = %.3f"
      % np.linalg.norm(lead))
prev = None
for eps in (0.4, 0.2, 0.1, 0.05, 0.025, 0.0125):
    Te = lambda a, b: expm(eps ** 2 * bl(Bt, xs[a], ys[b]) + eps ** 4 * bl(Ct, xs[a], ys[b]))  # noqa: E731
    H = Te(i, j) @ np.linalg.inv(Te(j, j)) @ Te(j, k) @ np.linalg.inv(Te(i, k))
    Lg = np.real(logm(H))
    res = np.linalg.norm(Lg - eps ** 2 * lead)
    c_ = 0.5 * np.linalg.norm(np.eye(dd) - H) ** 2
    c4 = 0.5 * eps ** 4 * np.linalg.norm(lead) ** 2
    rate = "" if prev is None else "; log2 ratio to previous eps %.2f" % np.log2(prev / res)
    print("prop:roleleading  eps = %.4g: ||log H^QK - eps^2 b(...)||/eps^4 = %.4f%s"
          % (eps, res / eps ** 4, rate))
    print("cor:quartic       eps = %.4g: c(H)/((1/2) eps^4 ||Z_2||^2) = %.6f; "
          "|c(H) - (1/2) eps^4 ||Z_2||^2|/eps^6 = %.3f" % (eps, c_ / c4, abs(c_ - c4) / eps ** 6))
    prev = res


# ================================================================ cor:basetwist
sec("cor:basetwist  (exact; random rational encodings in Q^3)")
rr = random.Random(SEED)
worst = Fr(0)
for _ in range(20):
    x = [rvec(rr, 3) for _ in range(3)]
    y = [rvec(rr, 3) for _ in range(3)]
    mm = [[(a + b) / 2 for a, b in zip(x[t], y[t])] for t in range(3)]
    ta = [vsub(x[t], y[t]) for t in range(3)]
    outer = lambda a, b: [[p * q for q in b] for p in a]       # noqa: E731
    W = outer(vsub(x[0], x[1]), vsub(y[1], y[2]))
    base = outer(vsub(mm[0], mm[1]), vsub(mm[1], mm[2]))
    role = sub(sub(smul(Fr(1, 2), outer(vsub(ta[0], ta[1]), vsub(mm[1], mm[2]))),
                   smul(Fr(1, 2), outer(vsub(mm[0], mm[1]), vsub(ta[1], ta[2])))),
               smul(Fr(1, 4), outer(vsub(ta[0], ta[1]), vsub(ta[1], ta[2]))))
    worst = max(worst, maxabs(sub(W, [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(base, role)])))
print("cor:basetwist  20 random triangles: max |W^QK - W^base - W^role| = %s (exact, in "
      "V (x) V; antisymmetrizing gives the wedge form)" % worst)

print("\nruntime %.1f s" % (time.perf_counter() - T0))
