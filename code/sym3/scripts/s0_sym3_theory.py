"""
s0_sym3_theory.py -- exact, build-time reachability table for the Sym^3 task.

WHY THIS EXISTS
---------------
a10/a13 established:  V^(x)3 carries the 273 with multiplicity 4; the wedge span
W = (L2 V (x) V)_273 + (V (x) L2 V)_273 has dim 819 and contains three of the four
copies, and Sym^3 V_273 is orthogonal to it (cos <= 6.9e-14).

That was measured only inside the 273-isotype, which is why it read as a
coincidence about one irrep.  It is not.  The statement is about the whole of
V^(x)3 and it has a one-line proof from the S3 slot action:

    a wedge in slots (1,2) is the functional  x |-> (I - tau12) x
    a wedge in slots (2,3) is the functional  x |-> (I - tau23) x

so the reachable functionals of a linear readout on BOTH slot placements are

    U + W  where U = im(I - tau12), W = im(I - tau23)
          = ( ker(I-tau12) cap ker(I-tau23) )^perp
          = ( fix(tau12) cap fix(tau23) )^perp
          = ( Sym^3 V )^perp                       [tau12, tau23 generate S3]

DUALLY, a symmetric degree-two channel gives im(I + tau12) + im(I + tau23)
= ( Lambda^3 V )^perp.

    THE WEDGE MISSES EXACTLY THE TOTALLY SYMMETRIC SUBSPACE (dim 3276).
    THE SYMMETRIC CHANNEL MISSES EXACTLY THE TOTALLY ANTISYMMETRIC ONE (2600).

Dimensions check by S3 characters on V^(x)3 (dim 17576 = 26^3):
    trivial isotype  3276, sign isotype 2600, standard isotype 11700 (mult 5850)
    dim im(I-tau12) = 2600 + 5850 = 8450 = 325*26                     [ok]
    dim (U + W)     = 8450 + 8450 - 2600 = 14300 = 17576 - 3276       [ok]

CONSEQUENCE FOR THE TASK.  If a,b,c are i.i.d. standard normal on the carrier
then E[x x^T] = I on V^(x)3, so for a target functional block C (17576 x m,
orthonormal columns) the BEST ACHIEVABLE R^2 of any linear readout on an arm
whose row space is R is exactly

        R^2_max  =  || P_R C ||_F^2 / m .

That turns the theorem into a number the training run must reproduce, per cell.
Nothing here is thresholded; every fraction is dumped.
"""
import os
import sys
import json
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from cf_core import DUMP                                              # noqa: E402

N = 26
N3 = N ** 3
A10 = os.path.join(DUMP, "raw", "a10_delta")
OUT = os.path.join(DUMP, "raw", "s1_sym3")
os.makedirs(OUT, exist_ok=True)

PERMS = list(itertools.permutations((0, 1, 2)))


def perm_sign(p):
    s = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]:
                s = -s
    return s


def apply_perm(C, p):
    """C is (17576, m) with x indexed row-major (i,j,k).  Permute the slots."""
    m = C.shape[1]
    return np.ascontiguousarray(
        C.reshape(N, N, N, m).transpose(p[0], p[1], p[2], 3).reshape(N3, m))


def P_sym(C):
    out = np.zeros_like(C)
    for p in PERMS:
        out += apply_perm(C, p)
    return out / 6.0


def P_anti(C):
    out = np.zeros_like(C)
    for p in PERMS:
        out += perm_sign(p) * apply_perm(C, p)
    return out / 6.0


def P_tau(C, which):
    """(I -+ tau) / 2 for tau = tau12 or tau23."""
    p = (1, 0, 2) if which == 12 else (0, 2, 1)
    return apply_perm(C, p)


# ---------------------------------------------------------------------------
# targets
# ---------------------------------------------------------------------------
_TCACHE = {}


def load_targets(seed=0):
    if seed in _TCACHE:
        return _TCACHE[seed]
    T = {}
    for nm, fn in (("sym3", "a10_copy_Sym3.npy"),
                   ("lam3", "a10_copy_Lam3.npy"),
                   ("delta273", "a10_copy_delta273.npy"),
                   ("f4xV273", "a10_copy_f4xV273.npy")):
        T[nm] = np.load(os.path.join(A10, fn)).astype(np.float64)
    rng = np.random.default_rng(seed)

    def orth(X):
        q, _ = np.linalg.qr(X)
        return q

    # generic 273-dim subspace of V^(x)3
    T["rand273"] = orth(rng.standard_normal((N3, 273)))
    # a 273-dim subspace INSIDE the full symmetric subspace (dim 3276) and
    # inside the full antisymmetric one (dim 2600).  These separate "the
    # obstruction is about the 273" from "the obstruction is about symmetry".
    T["symfull273"] = orth(P_sym(rng.standard_normal((N3, 273))))
    T["antifull273"] = orth(P_anti(rng.standard_normal((N3, 273))))
    _TCACHE[seed] = T
    return T


def main():
    T = load_targets()
    rep = {}

    # ---- character check on the S3 action --------------------------------
    tr = {}
    for p in PERMS:
        cyc = 0
        seen = set()
        for i in range(3):
            if i in seen:
                continue
            j = i
            while j not in seen:
                seen.add(j)
                j = p[j]
            cyc += 1
        tr["".join(map(str, p))] = N ** cyc
    d_triv = sum(tr[k] for k in tr) / 6.0
    d_sign = sum(perm_sign(p) * tr["".join(map(str, p))] for p in PERMS) / 6.0
    rep["s3_characters"] = dict(
        trace_of_tau=tr,
        dim_totally_symmetric=d_triv,
        dim_totally_antisymmetric=d_sign,
        dim_standard_isotype=N3 - d_triv - d_sign,
        dim_im_I_minus_tau=float(N3 - d_triv - (N3 - d_triv - d_sign) / 2.0),
        expect_325x26=325 * 26,
        dim_wedge_rowspace=float(N3 - d_triv),
        dim_sym_rowspace=float(N3 - d_sign))
    print("S3 characters on V^(x)3:")
    print(f"  totally symmetric   dim {d_triv:.0f}   (C(28,3) = {26*27*28//6})")
    print(f"  totally antisym     dim {d_sign:.0f}   (C(26,3) = {26*25*24//6})")
    print(f"  standard isotype    dim {N3 - d_triv - d_sign:.0f}")
    print(f"  im(I - tau12)       dim {N3 - d_triv - (N3-d_triv-d_sign)/2:.0f}"
          f"   (325*26 = {325*26})")
    print(f"  wedge row space     dim {N3 - d_triv:.0f}  = 17576 - 3276")
    print(f"  sym   row space     dim {N3 - d_sign:.0f}  = 17576 - 2600")

    # ---- the identity that carries the proof, checked numerically --------
    rng = np.random.default_rng(1)
    X = rng.standard_normal((N3, 8))
    chk = {
        "max|P_sym (I - tau12) x|": float(np.abs(P_sym(X - P_tau(X, 12))).max()),
        "max|P_sym (I - tau23) x|": float(np.abs(P_sym(X - P_tau(X, 23))).max()),
        "max|P_anti (I + tau12) x|": float(np.abs(P_anti(X + P_tau(X, 12))).max()),
        "max|P_anti (I + tau23) x|": float(np.abs(P_anti(X + P_tau(X, 23))).max()),
        "max|P_sym^2 - P_sym|": float(np.abs(P_sym(P_sym(X)) - P_sym(X)).max()),
        "max|P_anti^2 - P_anti|": float(np.abs(P_anti(P_anti(X)) - P_anti(X)).max()),
    }
    rep["projector_identities"] = chk
    print("\nprojector identities (all should be ~1e-15):")
    for k, v in chk.items():
        print(f"  {k:32s} {v:.3e}")

    # ---- per-target symmetry content and reachable fractions -------------
    print("\nper-target S3 content and EXACT best-achievable R^2 "
          "(sampled design, isotropic inputs):")
    print(f"  {'target':>12} {'m':>4} {'||C||^2':>10} {'sym frac':>10} "
          f"{'anti frac':>10} {'std frac':>10} | {'wedge':>9} {'sym':>9} "
          f"{'both/full':>10}")
    tab = {}
    for nm, C in T.items():
        m = C.shape[1]
        n2 = float((C * C).sum())
        s2 = float((P_sym(C) ** 2).sum())
        a2 = float((P_anti(C) ** 2).sum())
        std2 = n2 - s2 - a2
        r_wedge = (n2 - s2) / n2
        r_sym = (n2 - a2) / n2
        # single slot placement: row space = im(I -+ tau12), so the unreachable
        # part is the tau12-fixed (resp. tau12-anti) subspace, not the totally
        # symmetric one.  This is what makes the SECOND placement necessary.
        f12s = float(((C + apply_perm(C, (1, 0, 2))) ** 2).sum()) / 4.0
        f12a = float(((C - apply_perm(C, (1, 0, 2))) ** 2).sum()) / 4.0
        tab[nm] = dict(m=m, norm2=n2, sym_frac=s2 / n2, anti_frac=a2 / n2,
                       standard_frac=std2 / n2,
                       R2max_wedge=r_wedge, R2max_sym=r_sym,
                       R2max_both=1.0, R2max_full=1.0,
                       R2max_wedge_pad=r_wedge,
                       R2max_wedge12=f12a / n2, R2max_sym12=f12s / n2)
        print(f"  {nm:>12} {m:>4} {n2:>10.4f} {s2/n2:>10.6f} {a2/n2:>10.6f} "
              f"{std2/n2:>10.6f} | {r_wedge:>9.6f} {r_sym:>9.6f} {1.0:>10.6f}"
              f"  | 1-slot w {f12a/n2:>9.6f} s {f12s/n2:>9.6f}")
    rep["targets"] = tab

    # ---- cross-check against a10's principal angles ----------------------
    try:
        with open(os.path.join(A10, "a10_delta_line.json"), encoding="utf-8") as f:
            a10 = json.load(f)
        pa = a10.get("principal_angles", {})
        key = [k for k in pa if "Sym3" in k and ("W12" in k or "W23" in k)]
        rep["a10_crosscheck"] = {k: dict(cos_min=pa[k]["cos_min"],
                                         cos_max=pa[k]["cos_max"]) for k in key}
        print("\na10 cross-check (Sym3 vs the wedge slot placements):")
        for k in key:
            print(f"  {k}: cos in [{pa[k]['cos_min']:.3e}, {pa[k]['cos_max']:.3e}]")
    except Exception as e:                                     # noqa: BLE001
        rep["a10_crosscheck"] = f"unavailable: {e}"

    with open(os.path.join(OUT, "s0_theory.json"), "w", encoding="utf-8") as f:
        json.dump(rep, f, indent=1)
    print(f"\nwrote {OUT}/s0_theory.json")
    return rep


if __name__ == "__main__":
    main()
