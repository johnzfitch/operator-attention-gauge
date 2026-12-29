"""Numerical certificate for the two-placement wedge decoder.

This is an algebraic check, not a training run.  For generic rank-one tensors
``x = a (x) b (x) c`` it reconstructs ``x`` from

    (a ^ b) (x) c,    a (x) (b ^ c).

It also records a concrete non-identifiability witness for a single placement:
an orientation-preserving rotation of ``(a, b)`` leaves ``(a ^ b) (x) c``
unchanged while changing ``a (x) b (x) c``.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from cf_core import DUMP                                              # noqa: E402

N = 26
N_TRIALS = 100
SEED = 20260802
THETA = 0.731
OUT = os.path.join(DUMP, "raw", "s1_sym3", "s0b_decoder_certificate.json")


def wedge(a, b):
    return np.outer(a, b) - np.outer(b, a)


def encode(a, b, c):
    return (wedge(a, b)[:, :, None] * c[None, None, :],
            a[:, None, None] * wedge(b, c)[None, :, :])


def leading_rank_one(matrix):
    """Return left/right directions of a nonzero rank-one matrix."""
    u, _, vh = np.linalg.svd(matrix, full_matrices=False)
    return u[:, 0], vh[0]


def decode_tensor(f12, f23):
    """Reconstruct a rank-one tensor from its two adjacent wedge placements."""
    avec, b23vec = leading_rank_one(f23.reshape(N, N * N))
    a12vec, cvec = leading_rank_one(f12.reshape(N * N, N))
    a12 = a12vec.reshape(N, N)
    b23 = b23vec.reshape(N, N)

    # Numerical SVD can introduce a tiny symmetric part.  The two top left
    # singular subspaces are span(a,b) and span(b,c); their generic intersection
    # is the line [b].
    a12 = 0.5 * (a12 - a12.T)
    b23 = 0.5 * (b23 - b23.T)
    qa = np.linalg.svd(a12, full_matrices=False)[0][:, :2]
    qb = np.linalg.svd(b23, full_matrices=False)[0][:, :2]
    evals, evecs = np.linalg.eigh(qa @ qa.T + qb @ qb.T)
    bvec = evecs[:, np.argmax(evals)]

    x0 = np.einsum("i,j,k->ijk", avec, bvec, cvec)
    g12 = wedge(avec, bvec)[:, :, None] * cvec[None, None, :]
    scale = np.vdot(g12, f12).real / np.vdot(g12, g12).real
    return scale * x0


def relative_error(x, y):
    return float(np.linalg.norm(x - y) / np.linalg.norm(y))


def main():
    rng = np.random.default_rng(SEED)
    errors = []
    for _ in range(N_TRIALS):
        a, b, c = rng.standard_normal((3, N))
        f12, f23 = encode(a, b, c)
        x = np.einsum("i,j,k->ijk", a, b, c)
        errors.append(relative_error(decode_tensor(f12, f23), x))

    a, b, c = rng.standard_normal((3, N))
    ct, st = np.cos(THETA), np.sin(THETA)
    ar = ct * a + st * b
    br = -st * a + ct * b
    f12, _ = encode(a, b, c)
    f12r, _ = encode(ar, br, c)
    x = np.einsum("i,j,k->ijk", a, b, c)
    xr = np.einsum("i,j,k->ijk", ar, br, c)

    cert = {
        "kind": "algebraic_decoder_certificate_no_training",
        "seed": SEED,
        "dimension": N,
        "n_trials": N_TRIALS,
        "decoder": {
            "max_relative_tensor_error": float(np.max(errors)),
            "median_relative_tensor_error": float(np.median(errors)),
            "min_relative_tensor_error": float(np.min(errors)),
        },
        "single_placement_witness": {
            "rotation_radians": THETA,
            "relative_feature_change": relative_error(f12r, f12),
            "absolute_tensor_change": float(np.linalg.norm(xr - x)),
            "relative_tensor_change": relative_error(xr, x),
        },
        "method": (
            "Rank-one matricisations recover [a], [c], span(a,b), and "
            "span(b,c); the generic plane intersection recovers [b], and one "
            "least-squares scalar restores a tensor product."
        ),
    }
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
        f.write("\n")
    print(f"wrote {OUT}")
    print(json.dumps(cert, indent=2))


if __name__ == "__main__":
    main()
