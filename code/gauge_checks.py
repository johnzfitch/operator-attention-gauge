"""gauge_checks.py --- the Albert-carrier rows of the verification table of
"When is operator-valued attention more than scalar attention?" (sec:table).

Run from this directory:  python gauge_checks.py   (saved run: gauge_checks_output.txt)
Uses albert_num.py / albert_exact.py unchanged (packed coordinates
(a1,a2,a3, a in J_23, b in J_31, c in J_12), trace-form Gram diag(1,1,1,2 I_24)).

Provenance.  Every section below is copied verbatim, with its seed and code path,
from block_rows.py of the unified manuscript's code packet
(transporter-attention-r13/code/block_rows.py), together with the shared machinery
those sections use.  The printed numbers are therefore the same as the
corresponding lines of block_rows_output.txt there.  The sections of block_rows.py
that this note does not cite (closure, interface, moment, effects, Gamma_c, the
composite operator and the shortcuts) are not copied, nor is the Spin(8) sampler
that only they use (the so(8) basis is still built, for the first library line).
No section draws from a random stream shared with another section: each re-seeds
numpy.random.default_rng(20260809).  One printed section title differs from
block_rows.py: the gauge plate is FIG. 2 of the note (FIG. 8 of the manuscript).

Rows covered, in order (each printed line starts with the row label):
  blem:cochain            rho = F u_k, invertible and singular edge maps (27 x 27,
                          Gaussian, rank 27 and rank 20), and a factorable family
  prop:gaugereduction     flat reciprocal family -> C_i C_j^{-1}, reconstructed from
                          path products; the scalar-attention identity after the gauge
  blem:vertexgauge        the Albert example: the edge operator and context gauges of
                          the architecture paper's block; F^E = G_i F^B G_k^{-1},
                          H^E = G_i H^B G_i^{-1}; flat stays flat
  prop:leftonly           the data of FIG. 2 (same seed and code path as fig_gauge.py)
  cor:nottorsion          the Albert example: rho = 0 with F != 0 on an F_4 holonomy,
                          whose fixed space is three-dimensional
  prop:degen              rho^sigma = -sigma_ij on a flat connection

Conventions.  Norms of elements are trace-form norms; norms of operators are
Frobenius (or spectral where stated) norms in trace-form orthonormal coordinates,
X -> G^{1/2} X G^{-1/2}.  Spectral functions f(x) are computed as f(L_x) e.
No line of this script prints PASS/FAIL; every number printed is computed here.
The general (carrier-free) checks of the note are in general_bundle_checks.py.
"""
import itertools
import os
import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.linalg import expm, logm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import albert_num as A  # noqa: E402
import albert_exact as X  # noqa: E402

SEED = 20260809
DIM = 27
E = A.E.copy()
Gh = np.diag(np.sqrt(A.G))
Gi = np.diag(1.0 / np.sqrt(A.G))
I27 = np.eye(DIM)
T0 = time.perf_counter()


# ============================================================ shared machinery
def on(Xm):
    """Operator in trace-form orthonormal coordinates."""
    return Gh @ Xm @ Gi


def fro(Xm):
    return float(np.linalg.norm(on(Xm)))


def nrm(x):
    return float(np.sqrt(max(A.tf(x, x), 0.0)))


def fJ(x, f):
    Lh = on(A.L(x))
    Lh = 0.5 * (Lh + Lh.T)
    w, Qm = np.linalg.eigh(Lh)
    return Gi @ (Qm @ np.diag(f(w)) @ Qm.T) @ Gh @ E


def expJ(x):
    return expm(A.L(x)) @ E


def sqrtJ(x):
    return fJ(x, np.sqrt)


def isqrtJ(x):
    return fJ(x, lambda t: 1.0 / np.sqrt(t))


def logJ(x):
    return fJ(x, np.log)


def detJ(x):
    p1, p2 = A.tr(x), A.tf(x, x)
    p3 = A.tf(x, A.jo(x, x))
    return (p1 ** 3 - 3 * p1 * p2 + 2 * p3) / 6.0


def P(x):
    return A.P(x)


def polarU(q, K):
    rq = sqrtJ(q)
    S = P(rq) @ K
    return S, P(isqrtJ(S)) @ P(rq) @ P(sqrtJ(K))


def LogF4(U):
    Uh = on(U)
    return Gi @ np.real(logm(Uh)) @ Gh


def br(a, b):
    return a @ b - b @ a


def unit(i):
    v = np.zeros(DIM)
    v[i] = 1.0
    return v


def sharp(x):
    return A.jo(x, x) - A.tr(x) * x + 0.5 * (A.tr(x) ** 2 - A.tf(x, x)) * E


def cross(x, y):
    return sharp(x + y) - sharp(x) - sharp(y)


# trace-form orthonormal basis of V (columns)
BV = np.zeros((DIM, 26))
BV[:, 0] = (unit(0) - unit(1)) / np.sqrt(2)
BV[:, 1] = (unit(0) + unit(1) - 2 * unit(2)) / np.sqrt(6)
for k in range(3, DIM):
    BV[:, k - 1] = unit(k) / np.sqrt(2)
GV = np.diag(A.G)


def compressV(M):
    """26x26 matrix of z -> Pi_V M z on V, trace-form orthonormal basis."""
    return BV.T @ GV @ M @ BV


# the five value returns of prop:returns (float copies of returns.py)
def A1(x, y, z):
    return A.tf(x, y) / 26.0 * z


def A26(x, y, z):
    a = A.PiV(cross(x, y))
    return 3.0 / 14.0 * (A.jo(a, z) - A.tf(a, z) / 3.0 * E)


def A52(x, y, z):
    return -(br(A.L(x), A.L(y)) @ z) / 3.0


def A273(x, y, z):
    return 0.5 * (A.tf(x, z) * y - A.tf(y, z) * x) + (br(A.L(x), A.L(y)) @ z) / 3.0


def A324(x, y, z):
    return 0.5 * (A.tf(x, z) * y + A.tf(y, z) * x) - A1(x, y, z) - A26(x, y, z)


RET = (A1, A26, A52, A273, A324)


def opmat(fun, x, y):
    """27x27 matrix of z -> fun(x, y, Pi_V z)."""
    return np.array([fun(x, y, A.PiV(unit(j))) for j in range(DIM)]).T


# derivation basis and samplers ---------------------------------------------
def der_basis():
    Ls = [A.L(unit(i)) for i in range(DIM)]
    mats = [br(Ls[i], Ls[j]) for i, j in itertools.combinations(range(DIM), 2)]
    M = np.array([m.ravel() for m in mats])
    _, s, vt = np.linalg.svd(M, full_matrices=False)
    r = int(np.sum(s > 1e-9 * s[0]))
    return [vt[k].reshape(DIM, DIM) for k in range(r)], s[r - 1] / s[r]


DER, DGAP = der_basis()
_C3 = np.array([np.concatenate([D @ unit(i) for i in range(3)]) for D in DER]).T
_, _s8, _v8 = np.linalg.svd(_C3)
_r8 = int(np.sum(_s8 > 1e-8 * _s8[0]))
SO8 = [sum(c * D for c, D in zip(row, DER)) for row in _v8[_r8:]]
SO8GAP = _s8[_r8 - 1] / _s8[_r8] if _r8 < len(_s8) else np.inf


def rand_F4(rng):
    """The paper's sampler: exp(t xi/||xi||), xi normal in the 52 basis, t ~ U[0.2,3]."""
    xi = sum(c * D for c, D in zip(rng.standard_normal(len(DER)), DER))
    t = rng.uniform(0.2, 3.0)
    return expm(t * xi / fro(xi))




def rand_Strp(rng, s=0.5):
    """A structure-group element P(exp_J(s x)) g, x = rand_V, g = rand_F4."""
    return P(expJ(A.rand_V(rng, s))) @ rand_F4(rng)


# Gamma_c, the jet edge, O-hat, the context gauge ------------------------------
def residue(q, k):
    D = 0.5 * (P(sqrtJ(q)) @ k + P(sqrtJ(k)) @ q) - q - k + E
    return A.tr(D) / 3.0, A.PiV(D)


def Gamma_c(q, k, c):
    """con:gammac; P(exp_J(z)) = exp(2 L_z) is used for the shape factor and the
    principal real logarithm (logm) for the lift xi (def:log)."""
    a, x = residue(q, k)
    _, U = polarU(q, k)
    xi = LogF4(U)
    return (np.exp(c[0] * a / np.sqrt(78.0))
            * expm(c[1] / np.sqrt(7.0) * A.L(x)) @ expm(2.0 * c[2] / 3.0 * xi))


def Ohat(q, k, g):
    """con:offstruct carrier extension; g = (gamma_273, gamma_324)."""
    u, v = A.PiV(logJ(q)), A.PiV(logJ(k))
    MK = opmat(A273, u, v)
    MS = opmat(A324, u, v)
    return expm(g[1] * MS) @ expm(g[0] * MK)


def Gamma_jet(u, v, c):
    """con:jetedge with the B^iso of prop:bridge, one exponential."""
    a = A.PiV(cross(u, v))
    Xg = (c[0] * A.tf(u, v) / np.sqrt(702.0) * I27 + c[1] / np.sqrt(28.0) * A.L(a)
          + c[2] / 3.0 * br(A.L(u), A.L(v)))
    return expm(Xg)


def ctx_gauge(q, K, gates):
    """G_i of sec:composite-map: e^{g_d delta} P(S~^{g_s/2}) exp(g_u Log U)."""
    gd, gs, gu = gates
    S, U = polarU(q, K)
    delta = (np.log(detJ(q)) + np.log(detJ(K))) / 3.0
    St = np.exp(-delta) * S
    return np.exp(gd * delta) * expm(gs * A.L(logJ(St))) @ expm(gu * LogF4(U))


def block_tokens(rng, n=4, scale=0.8):
    hQ = [0.3 * rng.standard_normal() * E + A.rand_V(rng, scale) for _ in range(n)]
    hK = [0.3 * rng.standard_normal() * E + A.rand_V(rng, scale) for _ in range(n)]
    q = [expJ(h) for h in hQ]
    kap = [expJ(h) for h in hK]
    u = [A.PiV(h) for h in hQ]
    v = [A.PiV(h) for h in hK]
    s = np.array([[A.tf(u[i], v[j]) / np.sqrt(26.0) for j in range(n)] for i in range(n)])
    al = np.exp(s - s.max(axis=1, keepdims=True))
    al /= al.sum(axis=1, keepdims=True)
    Kagg = [sum(al[i, j] * kap[j] for j in range(n)) for i in range(n)]
    return q, kap, u, v, al, Kagg


def sec(title):
    print("\n== %s ==  (t = %.1f s)" % (title, time.perf_counter() - T0))


print("library: dim Der(J) = %d (gap %.1e); frame-fixing so(8) = %d (gap %.1e)"
      % (len(DER), DGAP, len(SO8), SO8GAP))
_rng = np.random.default_rng(SEED)
_x = A.rand_pos(_rng, 3.0, 1.0)
print("library: max |f(L_x)e - albert_num f(x)| / |f(x)| for exp, sqrt, log at a "
      "rand_pos(3,1) draw: %.1e"
      % max(nrm(fJ(_x, f) - g(_x)) / nrm(g(_x))
            for f, g in ((np.exp, A.exp_J), (np.sqrt, A.sqrt_J), (np.log, A.log_J))))



# ============================================================ blem:cochain
sec("blem:cochain")
rng = np.random.default_rng(SEED)
n = 4


def cochain_check(Tm, u):
    worst, Fmax = 0.0, 0.0
    for i, j, k in itertools.permutations(range(n), 3):
        d = lambda a, b: Tm[a, b] @ u[b] - u[a]       # noqa: E731
        rho = d(i, k) - d(i, j) - Tm[i, j] @ d(j, k)
        Fk = Tm[i, k] - Tm[i, j] @ Tm[j, k]
        worst = max(worst, np.linalg.norm(rho - Fk @ u[k]) / np.linalg.norm(Fk @ u[k]))
        Fmax = max(Fmax, np.linalg.norm(Fk))
    return worst, Fmax


Tinv = {(i, j): rng.standard_normal((DIM, DIM)) / np.sqrt(DIM)
        for i in range(n) for j in range(n)}
Tsing = {(i, j): (rng.standard_normal((DIM, 20)) @ rng.standard_normal((20, DIM))) / DIM
         for i in range(n) for j in range(n)}
u = [rng.standard_normal(DIM) for _ in range(n)]
for nm, fam in (("invertible (Gaussian 27x27)", Tinv), ("singular (rank 20)", Tsing)):
    Tm = np.empty((n, n), dtype=object)
    for (i, j), M in fam.items():
        Tm[i, j] = M
    ranks = sorted({int(np.linalg.matrix_rank(M)) for M in fam.values()})
    w, Fm = cochain_check(Tm, u)
    print("blem:cochain  %s edge maps, ranks %s, %d vertices, all 24 ordered triples: "
          "max ||rho - F u_k||/||F u_k|| = %.1e  (max ||F|| = %.2f)" % (nm, ranks, n, w, Fm))
Cs = [rand_Strp(rng) for _ in range(n)]
Tm = np.empty((n, n), dtype=object)
for i in range(n):
    for j in range(n):
        Tm[i, j] = Cs[i] @ np.linalg.inv(Cs[j])
fl = max(fro(Tm[i, k] - Tm[i, j] @ Tm[j, k]) / fro(Tm[i, k])
         for i, j, k in itertools.permutations(range(n), 3))
rh = max(nrm((Tm[i, k] @ u[k] - u[i]) - (Tm[i, j] @ u[j] - u[i]) - Tm[i, j] @ (Tm[j, k] @ u[k] - u[j]))
         / nrm(u[k]) for i, j, k in itertools.permutations(range(n), 3))
print("blem:cochain  factorable T = C_i C_j^{-1} (C_i structure-group): max ||F||/||T_ik|| = %.1e;"
      " max ||rho||/||u_k|| = %.1e" % (fl, rh))


# ===================================================== prop:gaugereduction
sec("prop:gaugereduction")
rng = np.random.default_rng(SEED)
n = 5
Ctrue = [rand_Strp(rng) for _ in range(n)]
Ered = {(i, j): Ctrue[i] @ np.linalg.inv(Ctrue[j]) for i in range(n) for j in range(n) if i != j}
recip = max(fro(Ered[(j, i)] @ Ered[(i, j)] - I27) for (i, j) in Ered)
flat = max(fro(Ered[(i, k)] - Ered[(i, j)] @ Ered[(j, k)]) / fro(Ered[(i, k)])
           for i, j, k in itertools.permutations(range(n), 3))
# reconstruction along the path 0 -> 1 -> 2 -> ... (root r = 0, C_r = I)
Crec = [I27]
for i in range(1, n):
    Crec.append(Ered[(i, i - 1)] @ Crec[i - 1])
rec = max(fro(Ered[(i, j)] - Crec[i] @ np.linalg.inv(Crec[j])) / fro(Ered[(i, j)]) for (i, j) in Ered)
al = rng.random((n, n))
al /= al.sum(axis=1, keepdims=True)
vv = [rng.standard_normal(DIM) for _ in range(n)]
att = 0.0
for i in range(n):
    y = sum(al[i, j] * (Ered[(i, j)] if i != j else I27) @ vv[j] for j in range(n))
    lhs = np.linalg.solve(Crec[i], y)
    rhs = sum(al[i, j] * np.linalg.solve(Crec[j], vv[j]) for j in range(n))
    att = max(att, nrm(lhs - rhs) / nrm(rhs))
print("prop:gaugereduction  complete directed graph, %d vertices, E = C_i C_j^{-1} with C_i "
      "structure-group: reciprocity residual %.1e; max ||F||/||E_ik|| = %.1e" % (n, recip, flat))
print("prop:gaugereduction  C_i rebuilt from path products (root 0, path 0->1->...->%d): "
      "max ||E_ij - C_i C_j^{-1}||/||E_ij|| = %.1e; scalar-attention identity after the gauge "
      "change, max rel. residual = %.1e" % (n - 1, rec, att))


# ======================================================= blem:vertexgauge
sec("blem:vertexgauge  (canonical block: jet edge x O-hat, r = I, G_i from (q_i, K_i))")
rng = np.random.default_rng(SEED)
n = 4
cG = (0.8, -0.6, 1.1)
gP = (0.5, -0.7)
gates = (0.7, 0.8, 0.9)
qT, kT, uT, vT, alT, KT = block_tokens(rng, n)
Gs = [ctx_gauge(qT[i], KT[i], gates) for i in range(n)]
Gsi = [np.linalg.inv(G) for G in Gs]
Bb = {(i, j): Gamma_jet(uT[i], vT[j], cG) @ Ohat(qT[i], kT[j], gP) for i in range(n) for j in range(n)}
Eb = {(i, j): Gs[i] @ Bb[(i, j)] @ Gsi[j] for (i, j) in Bb}
rF = rH = rInv = 0.0
FBmin = np.inf
for i, j, k in itertools.permutations(range(n), 3):
    FB = Bb[(i, k)] - Bb[(i, j)] @ Bb[(j, k)]
    FE = Eb[(i, k)] - Eb[(i, j)] @ Eb[(j, k)]
    FBmin = min(FBmin, fro(FB) / fro(Bb[(i, k)]))
    rF = max(rF, fro(FE - Gs[i] @ FB @ Gsi[k]) / fro(FE))
    HB = Bb[(i, j)] @ Bb[(j, k)] @ np.linalg.inv(Bb[(i, k)])
    HE = Eb[(i, j)] @ Eb[(j, k)] @ np.linalg.inv(Eb[(i, k)])
    rH = max(rH, fro(HE - Gs[i] @ HB @ Gsi[i]) / fro(HE))
    rInv = max(rInv, max(abs(np.trace(np.linalg.matrix_power(HE, m)) - np.trace(np.linalg.matrix_power(HB, m)))
                         / abs(np.trace(np.linalg.matrix_power(HB, m))) for m in (1, 2, 3)))
print("blem:vertexgauge  %d tokens, c = %s, gamma_perp = %s, gates (g_delta,g_s,g_u) = %s, "
      "24 ordered triples: min ||F^B||/||B_ik|| = %.3f (B is curved)" % (n, cG, gP, gates, FBmin))
print("blem:vertexgauge  max ||F^E - G_i F^B G_k^{-1}||/||F^E|| = %.1e; "
      "max ||H^E - G_i H^B G_i^{-1}||/||H^E|| = %.1e; max rel |tr (H^E)^m - tr (H^B)^m|, m<=3: %.1e"
      % (rF, rH, rInv))
Cf = [rand_Strp(rng) for _ in range(n)]
Bf = {(i, j): Cf[i] @ np.linalg.inv(Cf[j]) for i in range(n) for j in range(n)}
Ef = {(i, j): Gs[i] @ Bf[(i, j)] @ Gsi[j] for (i, j) in Bf}
flatB = max(fro(Bf[(i, k)] - Bf[(i, j)] @ Bf[(j, k)]) / fro(Bf[(i, k)])
            for i, j, k in itertools.permutations(range(n), 3))
flatE = max(fro(Ef[(i, k)] - Ef[(i, j)] @ Ef[(j, k)]) / fro(Ef[(i, k)])
            for i, j, k in itertools.permutations(range(n), 3))
print("blem:vertexgauge  flat stays flat: flat B = C_i C_j^{-1}: max ||F^B||/||B_ik|| = %.1e; "
      "after the same G_i: max ||F^E||/||E_ik|| = %.1e" % (flatB, flatE))


# ========================================================== prop:leftonly
sec("prop:leftonly  (FIG. 2 recomputed with fig_gauge.py's seed and code path)")
rng = np.random.default_rng(SEED)
Cs = []
for _ in range(3):
    x = A.rand_V(rng, 0.6)
    Cs.append(A.P(A.exp_J(0.5 * x)))
Bij = Cs[0] @ np.linalg.inv(Cs[1])
Bjk = Cs[1] @ np.linalg.inv(Cs[2])
Bik = Cs[0] @ np.linalg.inv(Cs[2])
gs = np.linspace(0.0, 1.0, 41)
Xg = [A.rand_V(rng, 1.0) for _ in range(3)]
two, left, fact = [], [], 0.0
for g in gs:
    G = [A.P(A.exp_J(0.5 * g * x)) for x in Xg]
    Eij = G[0] @ Bij @ np.linalg.inv(G[1])
    Ejk = G[1] @ Bjk @ np.linalg.inv(G[2])
    Eik = G[0] @ Bik @ np.linalg.inv(G[2])
    two.append(A.frob(Eik - Eij @ Ejk) / A.frob(Bik))
    Fl = G[0] @ Bik - (G[0] @ Bij) @ (G[1] @ Bjk)
    left.append(A.frob(Fl) / A.frob(Bik))
    pred = G[0] @ Bij @ (I27 - G[1]) @ Bjk
    if g > 0:
        fact = max(fact, A.frob(Fl - pred) / A.frob(Fl))
left = np.array(left)
print("prop:leftonly  left-only ||F||/||B_ik|| over context strength in (0,1]: min %.3g, "
      "at strength 1: %.3f, max %.3f; at strength 0: %.1e"
      % (left[1:].min(), left[-1], left.max(), left[0]))
print("prop:leftonly  vertex gauge on the same family: max ||F||/||B_ik|| = %.1e; "
      "factorization F = G_i B_ij (I - G_j) B_jk, max rel. residual = %.1e" % (max(two), fact))



# ========================================================== cor:nottorsion
sec("cor:nottorsion")
rng = np.random.default_rng(SEED)
Tij, Tjk, Tik = rand_F4(rng), rand_F4(rng), rand_F4(rng)
H = Tij @ Tjk @ np.linalg.inv(Tik)
Fop = Tik - Tij @ Tjk
s = np.linalg.svd(on(H - I27), compute_uv=False)
_, _, vt = np.linalg.svd(on(H - I27))
rk = int(np.sum(s > 1e-8 * s[0]))
fixb = Gi @ vt[rk:].T                          # Fix(H), packed coordinates
# H is trace-form orthogonal and fixes e, so Fix(H) = R e + (Fix(H) cap V)
fV = [A.PiV(fixb[:, m]) for m in range(fixb.shape[1])]
f = max(fV, key=nrm)
f = f / nrm(f)
uk = np.linalg.solve(Tik, f)
uk /= nrm(uk)
ui, uj = rng.standard_normal(DIM), rng.standard_normal(DIM)
rho = (Tik @ uk - ui) - (Tij @ uj - ui) - Tij @ (Tjk @ uk - uj)
wr = rng.standard_normal(DIM)
wr /= nrm(wr)
print("cor:nottorsion  edges = three random F_4 elements (paper's sampler); dim Fix(H) = %d "
      "(threshold 1e-8, gap %.1e); |H e - e| = %.1e"
      % (DIM - rk, s[rk - 1] / s[rk] if rk < len(s) else np.inf, nrm(H @ E - E)))
print("cor:nottorsion  u_k = T_ik^{-1} f, f unit traceless in Fix(H), ||u_k|| = 1: ||rho|| = %.1e; "
      "||H - I||_F = %.3f, ||H - I||_2 = %.3f; ||F||_F = %.3f; ||F w|| at a random unit w = %.3f"
      % (nrm(rho), fro(H - I27), np.linalg.norm(on(H - I27), 2), fro(Fop), nrm(Fop @ wr)))


# ============================================================== prop:degen
sec("prop:degen")
rng = np.random.default_rng(SEED)
n = 4
Cs = [rand_Strp(rng) for _ in range(n)]
sg = [rng.standard_normal(DIM) for _ in range(n)]
Tfl = {(i, j): Cs[i] @ np.linalg.inv(Cs[j]) for i in range(n) for j in range(n)}
Tcv = {(i, j): rand_Strp(rng) for i in range(n) for j in range(n)}
for nm, Tm in (("flat T = C_i C_j^{-1}", Tfl), ("curved T (independent structure-group edges)", Tcv)):
    r_flat = r_gen = 0.0
    for i, j, k in itertools.permutations(range(n), 3):
        s_ = lambda a, b: Tm[(a, b)] @ sg[b]                 # noqa: E731
        rs = s_(i, k) - s_(i, j) - Tm[(i, j)] @ s_(j, k)
        Fk = Tm[(i, k)] - Tm[(i, j)] @ Tm[(j, k)]
        r_gen = max(r_gen, nrm(rs - (Fk @ sg[k] - s_(i, j))) / nrm(rs))
        r_flat = max(r_flat, nrm(rs + s_(i, j)) / nrm(s_(i, j)))
    print("prop:degen  %s, 24 triples: max ||rho^sigma - (F sigma_k - sigma_ij)||/||rho^sigma|| = %.1e;"
          " max ||rho^sigma + sigma_ij||/||sigma_ij|| = %.3g" % (nm, r_gen, r_flat))



print("\nruntime %.1f s" % (time.perf_counter() - T0))
