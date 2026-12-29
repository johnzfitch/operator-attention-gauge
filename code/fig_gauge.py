#!/usr/bin/env python3
"""fig_gauge.py --- FIG. 2 of "When is operator-valued attention more than scalar
attention?": a flat edge family gauged two ways.

Run from this directory:  python fig_gauge.py   (writes ../figs/fig_gauge.pdf and
prints the quantities the caption and the verification table quote; the saved run
is fig_gauge_output.txt).

Provenance.  The function fig_gauge below is copied from fig_plates.py of the
unified manuscript's code packet (transporter-attention-r13/code/fig_plates.py),
with the same seed (20260809), the same draws and the same plotting code; the
plate is therefore the one printed there as FIG. 8.  The only additions are the
printed summary lines at the end of the function.

The example lives on the Albert carrier (albert_num.py): the edge maps and the
context factors are quadratic representations P(exp_J(x/2)) of positive elements.
Nothing in the plotted statement uses that carrier; prop:leftonly and
blem:vertexgauge hold for any invertible maps (general_bundle_checks.py).

Needs python/es_figure.py of the author's Etch & Sketch style kit, which is not public
(set ES_KIT to its python folder), and LuaLaTeX for the PGF backend.
"""
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("ES_KIT", ""))

from es_figure import es_style, es_save, ES_PALETTE  # noqa: E402
import matplotlib.pyplot as plt                    # noqa: E402

OUT = os.path.abspath(os.path.join(HERE, "..", "figs"))
os.makedirs(OUT, exist_ok=True)

BLUE, AMBER, FOREST, WINE, GREY, INK = ES_PALETTE

es_style(backend="pgf")

import albert_num as A                             # noqa: E402


def qproj(H):
    """Projective score ||H - (tr H / d) I||^2 / (2 ||H||^2), trace-form Frobenius norm."""
    d = H.shape[0]
    return A.frob(H - (np.trace(H) / d) * np.eye(d)) ** 2 / (2 * A.frob(H) ** 2)


def fig_gauge():
    """A flat edge family, gauged two ways: curvature conjugated, or created."""
    rng = np.random.default_rng(20260809)
    # a flat family B_{i<-j} = C_i C_j^{-1}
    Cs = []
    for _ in range(3):
        x = A.rand_V(rng, 0.6)
        Cs.append(A.P(A.exp_J(0.5 * x)))
    Bij = Cs[0] @ np.linalg.inv(Cs[1])
    Bjk = Cs[1] @ np.linalg.inv(Cs[2])
    Bik = Cs[0] @ np.linalg.inv(Cs[2])
    gs = np.linspace(0.0, 1.0, 41)
    Xg = [A.rand_V(rng, 1.0) for _ in range(3)]
    two, left, base = [], [], []
    for g in gs:
        G = [A.P(A.exp_J(0.5 * g * x)) for x in Xg]
        Eij = G[0] @ Bij @ np.linalg.inv(G[1])
        Ejk = G[1] @ Bjk @ np.linalg.inv(G[2])
        Eik = G[0] @ Bik @ np.linalg.inv(G[2])
        two.append(A.frob(Eik - Eij @ Ejk))
        Hij, Hjk, Hik = G[0] @ Bij, G[1] @ Bjk, G[0] @ Bik
        left.append(A.frob(Hik - Hij @ Hjk))
        base.append(A.frob(Bik))
    # Panel (b), added in round 5: the role-complete loops of the same insertions, and a
    # curved positive control.  Self-edges are E_{t<-t}: I under the vertex gauge, G_t
    # under left-only insertion.  The control replaces B_{i<-k} by B_{i<-k} P(exp(g y/2)),
    # y a further random traceless element, so its loop is not a scalar for g > 0.
    yc = A.rand_V(rng, 1.0)
    rc_two, rc_left, rc_ctrl = [], [], []
    for g in gs:
        G = [A.P(A.exp_J(0.5 * g * x)) for x in Xg]
        Eij = G[0] @ Bij @ np.linalg.inv(G[1])
        Ejk = G[1] @ Bjk @ np.linalg.inv(G[2])
        Eik = G[0] @ Bik @ np.linalg.inv(G[2])
        rc_two.append(qproj(Eij @ Ejk @ np.linalg.inv(Eik)))          # E_jj = I
        Hij, Hjk, Hik = G[0] @ Bij, G[1] @ Bjk, G[0] @ Bik
        rc_left.append(qproj(Hij @ np.linalg.inv(G[1]) @ Hjk @ np.linalg.inv(Hik)))  # E_jj = G_j
        Bik_c = Bik @ A.P(A.exp_J(0.5 * g * yc))
        rc_ctrl.append(qproj(Bij @ Bjk @ np.linalg.inv(Bik_c)))
    fig, (ax, bx) = plt.subplots(2, 1, figsize=(5.5, 4.9), sharex=True)
    ax.semilogy(gs, np.maximum(np.array(left) / np.array(base), 1e-18),
                color=WINE, lw=1.5, label=r"receiver-side context $G_iB_{i\leftarrow j}$")
    ax.semilogy(gs, np.maximum(np.array(two) / np.array(base), 1e-18),
                color=FOREST, lw=1.5,
                label=r"vertex gauge $G_iB_{i\leftarrow j}G_j^{-1}$")
    ax.set_ylim(1e-18, 5e1)
    ax.set_ylabel(r"$\lVert F_{ijk}\rVert_F/\lVert B_{i\leftarrow k}\rVert_F$")
    ax.legend(frameon=False, loc="center right")
    ax.text(0.02, 2e1, "(a) single-fiber curvature", color=INK, fontsize=7.6, va="top")
    ax.text(0.30, 6e-14, "rounding level: the underlying family is flat",
            color=GREY, fontsize=7.2)
    bx.semilogy(gs, np.maximum(np.array(rc_left), 1e-34), color=WINE, lw=1.5,
                label="receiver-side context")
    bx.semilogy(gs, np.maximum(np.array(rc_two), 1e-34), color=FOREST, lw=1.5, ls="--",
                label="vertex gauge")
    bx.semilogy(gs, np.maximum(np.array(rc_ctrl), 1e-34), color=BLUE, lw=1.5,
                label="curved control")
    bx.set_ylim(1e-34, 1e1)
    bx.set_xlabel("context strength $s$ (control: curvature strength)")
    bx.set_ylabel("$q(H^{QK}_{ijk})$")
    bx.legend(frameon=False, loc="center right")
    bx.text(0.02, 1.5, "(b) role-complete loop, distance from the scalars", color=INK,
            fontsize=7.6, va="top")
    fig.tight_layout()
    es_save(fig, os.path.join(OUT, "fig_gauge.pdf"))
    plt.close(fig)
    print("FIG. 2b  role-complete q(H): vertex gauge max over strengths = %.1e; left-only max = %.1e; "
          "curved control at strength 1 = %.3g, min over (0,1] = %.3g"
          % (max(rc_two), max(rc_left), rc_ctrl[-1], min(rc_ctrl[1:])))
    lr = np.array(left) / np.array(base)
    tr = np.array(two) / np.array(base)
    flat = max(A.frob(Bik - Bij @ Bjk) / A.frob(Bik), 0.0)
    print("FIG. 2  underlying family B = C_i C_j^{-1}: ||F^B||/||B_ik|| = %.1e" % flat)
    print("FIG. 2  vertex gauge: max ||F||/||B_ik|| over 41 strengths in [0,1] = %.1e" % tr.max())
    print("FIG. 2  left-only: ||F||/||B_ik|| at strength 0 = %.1e; min over (0,1] = %.3g; "
          "at strength 1 = %.3f" % (lr[0], lr[1:].min(), lr[-1]))


if __name__ == "__main__":
    print("building gauge")
    fig_gauge()
    print("done")
