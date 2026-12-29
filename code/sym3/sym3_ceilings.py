"""sym3_ceilings.py --- regenerate the closed-form ceilings of the Sym^3 experiment.

Standalone: numpy and albert_num.py / albert_exact.py from the parent code/ folder.  It replaces the
campaign's s0_sym3_theory.py, which read target bases produced by an earlier
representation-theory step (a10) that are not shipped.

What it computes, for V = the 26-dimensional traceless part of the Albert algebra in
trace-form orthonormal coordinates, and x = a (x) b (x) c with a, b, c i.i.d. standard
normal on V (so E[x x^T] = I on V(x)V(x)V, dimension 17576):

  1. the S3 character count on V(x)3 (trivial 3276, sign 2600, standard 11700);
  2. the projector identities behind the linear-access proposition;
  3. for each target block C (17576 x 273, orthonormal columns) the best achievable
     R^2 of a linear readout whose row space is R, which is ||P_R C||_F^2 / 273, for
     the arms of the experiment:
        wedge (both slot placements)   R = (Sym^3 V)^perp
        sym   (both slot placements)   R = (Lambda^3 V)^perp
        wedge12 (one placement)        R = im(I - tau12)
        sym12   (one placement)        R = im(I + tau12)
        both, full                     R = everything (ceiling 1)
        wedge_pad                      same row space as wedge;
  4. the targets:
        rand273      a uniformly random 273-dimensional subspace (seed 0), and the two
        symfull273 / antifull273 random 273-dimensional subspaces inside Sym^3 V and
                     Lambda^3 V (the next two draws of the same generator) --- their
                     ceilings are the ceilings of ANY target inside Sym^3 V or Lambda^3 V,
                     in particular of the experiment's "273 in Sym^3" and "273 in
                     Lambda^3" targets, because R^2_max depends only on the subspace and
                     the arms' row spaces are unions of S3-isotypic pieces;
        f4xV273      the 273 inside V (x) f_4, with f_4 = Der(J) acting on V and embedded
                     in Lambda^2 V on slots (2,3); built here from the F4 Casimir of
                     V (x) f_4 (dimension 1352 = 26 + 273 + 1053, multiplicity one).
     and compares every number with records/s0_theory.json when that file is present.

Run:  python sym3_ceilings.py   (saved output: sym3_ceilings_output.txt)
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import albert_num as AN                                     # noqa: E402

N = 26
N3 = N ** 3
PERMS = list(itertools.permutations((0, 1, 2)))


def perm_sign(p):
    s = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]:
                s = -s
    return s


def apply_perm(C, p):
    m = C.shape[1]
    return np.ascontiguousarray(
        C.reshape(N, N, N, m).transpose(p[0], p[1], p[2], 3).reshape(N3, m))


def P_sym(C):
    return sum(apply_perm(C, p) for p in PERMS) / 6.0


def P_anti(C):
    return sum(perm_sign(p) * apply_perm(C, p) for p in PERMS) / 6.0


def orth(X):
    q, _ = np.linalg.qr(X)
    return q


def ceilings(C):
    n2 = float((C * C).sum())
    s2 = float((P_sym(C) ** 2).sum())
    a2 = float((P_anti(C) ** 2).sum())
    t12 = apply_perm(C, (1, 0, 2))
    f12s = float(((C + t12) ** 2).sum()) / 4.0
    f12a = float(((C - t12) ** 2).sum()) / 4.0
    return dict(m=C.shape[1], norm2=n2, sym_frac=s2 / n2, anti_frac=a2 / n2,
                standard_frac=(n2 - s2 - a2) / n2,
                R2max_wedge=(n2 - s2) / n2, R2max_sym=(n2 - a2) / n2,
                R2max_wedge12=f12a / n2, R2max_sym12=f12s / n2,
                R2max_both=1.0, R2max_full=1.0, R2max_wedge_pad=(n2 - s2) / n2)


# ------------------------------------------------- V in trace-form coordinates

GH = np.diag(np.sqrt(AN.G))                 # y = GH x is trace-form orthonormal
GI = np.diag(1.0 / np.sqrt(AN.G))
eh = GH @ AN.E
eh = eh / np.linalg.norm(eh)
Qfull, _ = np.linalg.qr(np.column_stack([eh, np.eye(27)]))
QV = Qfull[:, 1:27]                         # 27 x 26, orthonormal basis of V (y-coords)
assert np.allclose(QV.T @ eh, 0)


def on_V(M):
    """A packed-coordinate operator preserving V, written on the 26-dim basis QV."""
    return QV.T @ (GH @ M @ GI) @ QV


def f4_basis():
    """Der(J) = span [L_a, L_b], restricted to V; orthonormal for -tr(XY)."""
    Ls = [AN.L(np.eye(27)[i]) for i in range(27)]
    rows = []
    for i in range(27):
        for j in range(i + 1, 27):
            D = Ls[i] @ Ls[j] - Ls[j] @ Ls[i]
            rows.append(on_V(D).ravel())
    A = np.array(rows)
    U, s, Vt = np.linalg.svd(A, full_matrices=False)
    r = int((s > 1e-9 * s[0]).sum())
    X = Vt[:r].reshape(r, N, N)
    return X, r


def main():
    print("S3 characters on V(x)3, |V| = 26:")
    tr = {p: N ** len({frozenset(_cyc(p, i)) for i in range(3)}) for p in PERMS}
    d_triv = sum(tr.values()) / 6
    d_sign = sum(perm_sign(p) * tr[p] for p in PERMS) / 6
    print("  trivial %d (C(28,3) = %d), sign %d (C(26,3) = %d), standard %d,"
          " im(I - tau12) %d (325*26 = %d)"
          % (d_triv, 26 * 27 * 28 // 6, d_sign, 26 * 25 * 24 // 6, N3 - d_triv - d_sign,
             N3 - d_triv - (N3 - d_triv - d_sign) / 2, 325 * 26))
    print("  dim (Sym^3 V)^perp = %d - %d = %d" % (N3, d_triv, N3 - d_triv))

    rng1 = np.random.default_rng(1)
    X = rng1.standard_normal((N3, 8))
    t12 = lambda C: apply_perm(C, (1, 0, 2))       # noqa: E731
    t23 = lambda C: apply_perm(C, (0, 2, 1))       # noqa: E731
    pid = {
        "max|P_sym (I - tau12) x|": np.abs(P_sym(X - t12(X))).max(),
        "max|P_sym (I - tau23) x|": np.abs(P_sym(X - t23(X))).max(),
        "max|P_anti (I + tau12) x|": np.abs(P_anti(X + t12(X))).max(),
        "max|P_anti (I + tau23) x|": np.abs(P_anti(X + t23(X))).max(),
        "max|P_sym^2 - P_sym|": np.abs(P_sym(P_sym(X)) - P_sym(X)).max(),
        "max|P_anti^2 - P_anti|": np.abs(P_anti(P_anti(X)) - P_anti(X)).max(),
    }
    print("projector identities: max residual %.1e" % max(pid.values()))

    # ---- f4 and the 273 in V (x) f4
    Xf, r = f4_basis()
    print("dim Der(J)|_V =", r, "; antisymmetric:", np.abs(Xf + Xf.transpose(0, 2, 1)).max() < 1e-12)
    # V (x) f4: basis e_i (x) X_a ; f4 acts on V by X, on f4 by ad
    ad = np.einsum("aij,bjk->abik", Xf, Xf) - np.einsum("bij,ajk->abik", Xf, Xf)
    adc = np.einsum("abik,cik->cab", ad, Xf)        # coefficients of [X_a, X_b] on X_c
    adc = adc.transpose(1, 0, 2)                    # [a][c][b]: (ad X_a)_{c b}
    nV, nf = N, r
    Cas = np.zeros((nV * nf, nV * nf))
    for a in range(r):
        rho = np.kron(Xf[a], np.eye(nf)) + np.kron(np.eye(nV), adc[a])
        Cas += rho @ rho
    w, Vv = np.linalg.eigh(Cas)
    vals = np.round(w, 6)
    clusters = sorted({v: int((vals == v).sum()) for v in set(vals)}.items())
    print("Casimir on V(x)f4 (dim %d): eigenvalue x multiplicity:" % (nV * nf),
          ", ".join("%.4f x %d" % c for c in clusters))
    lam273 = [v for v, m in clusters if m == 273]
    assert len(lam273) == 1
    B = Vv[:, vals == lam273[0]]                    # (26*52) x 273
    # embed: e_i (x) X_a  ->  e_i (x) sum_{jk} (X_a)_{jk} e_j (x) e_k   (slots 2,3)
    Bt = B.reshape(nV, nf, 273)
    C = np.einsum("iam,ajk->ijkm", Bt, Xf).reshape(N3, 273)
    C = orth(C)
    T = {"f4xV273": C}

    rng = np.random.default_rng(0)
    T["rand273"] = orth(rng.standard_normal((N3, 273)))
    T["symfull273"] = orth(P_sym(rng.standard_normal((N3, 273))))
    T["antifull273"] = orth(P_anti(rng.standard_normal((N3, 273))))

    keys = ["sym_frac", "anti_frac", "standard_frac", "R2max_wedge", "R2max_sym",
            "R2max_wedge12", "R2max_sym12", "R2max_both", "R2max_full", "R2max_wedge_pad"]
    rec = None
    p = os.path.join(HERE, "records", "s0_theory.json")
    if os.path.exists(p):
        rec = json.load(open(p, encoding="utf-8"))["targets"]
    print("\nceilings (best achievable R^2 of a linear readout, isotropic inputs):")
    print("  %-12s " % "target" + " ".join("%13s" % k.replace("R2max_", "") for k in keys))
    worst = 0.0
    for nm, Cm in T.items():
        c = ceilings(Cm)
        print("  %-12s " % nm + " ".join("%13.9f" % c[k] for k in keys))
        if rec is not None:
            refs = [nm] + (["delta273"] if nm == "f4xV273" else []) + \
                   (["sym3"] if nm == "symfull273" else []) + \
                   (["lam3"] if nm == "antifull273" else [])
            for ref in refs:
                d = max(abs(c[k] - rec[ref][k]) for k in keys)
                worst = max(worst, d)
                print("  %-12s   vs records/s0_theory.json[%s]: max |difference| %.1e"
                      % ("", ref, d))
    if rec is not None:
        print("\nlargest difference from the recorded ceilings: %.1e" % worst)


def _cyc(p, i):
    seen, j = [], i
    while j not in seen:
        seen.append(j)
        j = p[j]
    return seen


if __name__ == "__main__":
    main()
