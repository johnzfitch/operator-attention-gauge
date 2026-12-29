"""albert_num.py --- double-precision H_3(O) built from the exact structure tensor.

Same packed convention as albert_exact.  Used only for figures and for the
regression rows; every mathematical claim in the paper is settled exactly
elsewhere.
"""
import numpy as np
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from albert_exact import (struct_tensor, DIM, GRAM, E as E_EXACT, basis, F)

_CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "struct.npy")


def _build():
    if os.path.exists(_CACHE):
        return np.load(_CACHE)
    c = struct_tensor()
    T = np.zeros((DIM, DIM, DIM))
    for i in range(DIM):
        for j in range(DIM):
            cij = c[i][j]
            for k in range(DIM):
                if cij[k]:
                    T[i, j, k] = float(cij[k])
    np.save(_CACHE, T)
    return T


T = _build()
G = np.array([float(g) for g in GRAM])
E = np.array([1.0, 1.0, 1.0] + [0.0] * 24)


def jo(x, y):
    return np.einsum("ijk,i,j->k", T, x, y)


def tf(x, y):
    return float(np.sum(G * x * y))


def tr(x):
    return float(x[0] + x[1] + x[2])


def L(x):
    return np.einsum("ijk,i->kj", T, x)


def P(x):
    Lx = L(x)
    return 2 * Lx @ Lx - L(jo(x, x))


def PiV(x):
    return x - (tr(x) / 3.0) * E


# ---- spectral calculus on J via the multiplication operator ------------------
# L_x is self-adjoint for the trace form, and L_x^n e = x^n, so for any function f
# defined on spec(L_x) (which contains spec(x)) one has f(x) = f(L_x) e.  L_x is
# diagonalized by eigh in trace-form orthonormal coordinates; no characteristic
# polynomial is formed, so repeated and clustered eigenvalues cost no accuracy.
# The eigenvalues of x, with multiplicity, are the eigenvalues of L_x weighted by
# the squared component of e in each eigenspace (e = c_1 + c_2 + c_3 for a frame
# of x, and each c_i has trace-form norm 1).

_GH = np.diag(np.sqrt(G))
_GI = np.diag(1.0 / np.sqrt(G))
_EH = _GH @ E


def _eigL(x):
    M = _GH @ L(x) @ _GI
    return np.linalg.eigh(0.5 * (M + M.T))


def _clusters(x, rtol=1e-9):
    """(value, multiplicity in x, idempotent) for each eigenvalue of x."""
    w, V = _eigL(x)
    ov = V.T @ _EH
    scale = max(1.0, float(np.max(np.abs(w))))
    out, i = [], 0
    while i < len(w):
        j = i
        while j + 1 < len(w) and w[j + 1] - w[j] <= rtol * scale:
            j += 1
        m = int(round(float(np.sum(ov[i:j + 1] ** 2))))
        if m > 0:
            c = _GI @ (V[:, i:j + 1] @ ov[i:j + 1])
            out.append((float(np.mean(w[i:j + 1])), m, c))
        i = j + 1
    assert sum(m for _, m, _ in out) == 3, out
    return out


def spectrum(x):
    """The three Jordan eigenvalues of x, with multiplicity, in decreasing order."""
    return np.sort(np.array([l for l, m, _ in _clusters(x) for _ in range(m)]))[::-1]


def idempotents(x):
    """Distinct eigenvalues of x and their spectral idempotents."""
    cl = _clusters(x)
    return np.array([l for l, _, _ in cl]), [c for _, _, c in cl]


def func(x, f):
    """f(x) = f(L_x) e, for f defined on the spectrum of L_x."""
    w, V = _eigL(x)
    return _GI @ (V @ (f(w) * (V.T @ _EH)))


def sqrt_J(x):
    return func(x, np.sqrt)


def invsqrt_J(x):
    return func(x, lambda t: 1.0 / np.sqrt(t))


def exp_J(x):
    return func(x, np.exp)


def log_J(x):
    return func(x, np.log)


def detJ(x):
    lam = spectrum(x)
    return float(np.prod(lam))


# ---- the polar compact factor ------------------------------------------------

def polar(q, K):
    """Return (S, U, delta) with P(q^{1/2})P(K^{1/2}) = P(S^{1/2}) U."""
    rq = sqrt_J(q)
    Pq = P(rq)
    S = Pq @ K
    A = Pq @ P(sqrt_J(K))
    U = P(invsqrt_J(S)) @ A
    delta = np.log(detJ(S)) / 3.0
    return S, U, delta


def logm_real(U):
    """Real matrix logarithm of an orthogonal-in-the-trace-form operator."""
    from scipy.linalg import logm
    Gh = np.diag(np.sqrt(G))
    Gi = np.diag(1.0 / np.sqrt(G))
    Uh = Gh @ U @ Gi                     # orthogonal in the flat metric
    Xh = np.real(logm(Uh))
    return Gi @ Xh @ Gh


def frob(A):
    Gh = np.diag(np.sqrt(G))
    Gi = np.diag(1.0 / np.sqrt(G))
    return float(np.linalg.norm(Gh @ A @ Gi))


def rand_V(rng, scale=1.0):
    x = rng.standard_normal(DIM)
    v = PiV(x)
    n = np.sqrt(tf(v, v))
    return scale * v / n


def rand_pos(rng, eta=3.0, sigma=1.0):
    """Random positive element exp_J(eta e/3 + sigma x), with x = Pi_V z / |Pi_V z|
    for z standard normal in packed coordinates and the norm the trace form.
    Varying sigma varies shape; varying eta varies scale."""
    return exp_J((eta / 3.0) * E + rand_V(rng, sigma))


# ---- class coordinates of U in the complementary SU(3) -----------------------

def su3_angles(U, tol=1e-6):
    """Recover (t1,t2,t3) with U ~ diag(e^{2 pi i t_k}) in the 3 of the
    complementary SU(3), from the eigenvalue multiplicities of U on J.

    J = (1,1) + (1,8) + (3,3bar) + (3bar,3) as H x H'-modules, so the angles of
    U on J are 0 (real multiplicity 3), +- 2 pi t_k (real multiplicity 6 each)
    and +- 2 pi (t_i - t_j) (real multiplicity 2 each).
    """
    ev = np.linalg.eigvals(U)
    ang = np.angle(ev)
    groups = []
    for a in ang:
        placed = False
        for g in groups:
            if abs(abs(a) - abs(g[0])) < tol * max(1.0, abs(g[0])) or \
               abs(abs(a) - abs(g[0])) < 1e-6:
                g.append(a)
                placed = True
                break
        if not placed:
            groups.append([a])
    six = sorted([abs(g[0]) for g in groups if len(g) == 6])
    if len(six) != 3:
        return None
    t = np.array(six) / (2 * np.pi)
    # fix signs so that the sum is an integer
    best = None
    for s in range(8):
        sg = np.array([1 if (s >> i) & 1 == 0 else -1 for i in range(3)])
        tt = sg * t
        r = tt.sum()
        if abs(r - round(r)) < 1e-6:
            cand = tt - (round(r) / 3.0)
            cand = np.sort(cand)[::-1]
            if best is None:
                best = cand
    return best


def alcove_rep(t):
    """Move (t1,t2,t3), sum zero, into the closed SU(3) alcove
    t1 >= t2 >= t3, t1 - t3 <= 1, using the affine Weyl group."""
    if t is None:
        return None
    t = np.sort(np.array(t))[::-1]
    for _ in range(60):
        if t[0] - t[2] <= 1 + 1e-12:
            break
        t = np.array([t[2] + 1.0, t[1], t[0] - 1.0])
        t = np.sort(t)[::-1]
    t = t - t.sum() / 3.0
    return np.sort(t)[::-1]
