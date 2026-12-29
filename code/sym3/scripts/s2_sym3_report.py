"""
s2_sym3_report.py -- aggregate the Sym^3 task grid against the exact prediction.

REVISED 2026-08-02 after two read-only external reviews.  Four defects in the
first version of this script are fixed here:

 (1) It applied the closed-form Gaussian ceiling to EVERY design.  That is only
     valid where E[x x^T] = I, i.e. the `sampled` design.  For the id designs the
     population second moment is M (x) M (x) M, which is S3-invariant but not the
     identity, so only the 0 and 1 entries carry over -- and the 0 entries only
     for an S3-invariant population, which the hash-filtered split is not exactly.
     Intermediate fractions (1/3, 3/4, 0.8136) are Gaussian-specific and are now
     withheld off `sampled`.
 (2) The readability gate tested one cell per design (wedge_lin/lam3) and applied
     the verdict to every arm.  Measured counterexamples: learnedwide/adam passes
     on wedge_lin and sym_lin but its both_lin control returns -0.00017;
     learned/adam both_lin/lam3 succeeds in 1 of 3 seeds.  The gate is now
     per (design, optimiser, arm, seed).
(3) delta273 and f4xV273 are two bases of the SAME subspace (273/273 principal
    cosines 1.0; direct raw-array projection residual 3.25e-8).  They were being counted as
     independent evidence.  Now flagged.
 (4) "Adam manufactures signal" overstated a negative R^2.  The measurable fact is
     instability at the tested lr; pre-clip gradient norms were not recorded, so
     no mechanism is asserted.

Nothing is thresholded; the raw per-cell numbers are all written out.
"""
import os
import sys
import json
import glob
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from cf_core import DUMP                                              # noqa: E402
import s1_sym3_task as S                                              # noqa: E402

OUT = os.path.join(DUMP, "raw", "s1_sym3")
RUNS = os.path.join(OUT, "runs")
REPORTS = os.path.join(DUMP, "reports")
DECODER_CERT = os.path.join(OUT, "s0b_decoder_certificate.json")

PRED_KEY = {
    "wedge_lin": "R2max_wedge", "sym_lin": "R2max_sym",
    "wedge12_lin": "R2max_wedge12", "sym12_lin": "R2max_sym12",
    "both_lin": "R2max_both", "full_lin": "R2max_full",
    "wedge_pad_lin": "R2max_wedge_pad",
    "wedge_mlp": None, "sym_mlp": None, "wedge_mlp_res": None, "mlp_raw": None,
}
# the rowspace an MLP arm's INPUTS span -- bounds a linear readout on them, not
# the MLP itself
MLP_INHERITS = {"wedge_mlp": "R2max_wedge", "sym_mlp": "R2max_sym",
                "wedge_mlp_res": "R2max_wedge", "mlp_raw": None}
# each arm's own reachable control: the target on which THAT arm's ceiling is 1
ARM_CONTROL = {
    "wedge_lin": ["lam3"], "wedge12_lin": ["lam3"], "wedge_pad_lin": ["lam3"],
    "wedge_mlp": ["lam3"], "wedge_mlp_res": ["lam3"],
    "sym_lin": ["sym3"], "sym12_lin": ["sym3"], "sym_mlp": ["sym3"],
    "both_lin": ["lam3", "sym3"], "full_lin": ["lam3", "sym3"],
    "mlp_raw": [],                       # no reachable control exists for it
}
GATE = 0.90
DUP = ("delta273", "f4xV273")            # same subspace, not independent evidence


def split_audit():
    """Reproduce the actual hash split and permutation exposure from its definition."""
    vocab = S.VOCAB
    mod, mult = 1000003, 2654435761

    def held(flat):
        return ((flat.astype(np.int64) * mult) % mod) % 10 < 3

    cand = (np.arange(8192 * 40, dtype=np.int64) * 7919) % (vocab ** 3)
    test = cand[held(cand)][:8192]
    i = test // (vocab * vocab)
    j = (test // vocab) % vocab
    k = test % vocab
    perms = np.stack((i * vocab * vocab + k * vocab + j,
                      j * vocab * vocab + i * vocab + k,
                      j * vocab * vocab + k * vocab + i,
                      k * vocab * vocab + i * vocab + j,
                      k * vocab * vocab + j * vocab + i), axis=1)
    train_pos = ~held(perms)
    unique_train = []
    for original, p, mask in zip(test, perms, train_pos):
        unique_train.append(len({int(x) for x, ok in zip(p, mask)
                                 if ok and int(x) != int(original)}))
    unique_train = np.asarray(unique_train)

    # Multiplication by `mult` permutes each full residue period because mod is
    # prime.  Count complete periods analytically and only enumerate the tail.
    total = vocab ** 3
    periods, tail = divmod(total, mod)
    tail_flat = np.arange(tail, dtype=np.int64)
    n_train = periods * 700000 + int((~held(tail_flat)).sum())
    n_draws = 8000 * 256
    p_one = 1.0 - (1.0 - 1.0 / n_train) ** n_draws
    p_any_unique = np.mean(1.0 - (1.0 - unique_train / n_train) ** n_draws)
    return dict(n_test=len(test), any_train_twin=int((unique_train > 0).sum()),
                mean_positional_train_perms=float(train_pos.sum(1).mean()),
                mean_unique_train_twins=float(unique_train.mean()),
                n_train=n_train, n_draws=n_draws,
                p_one_train_triple_drawn=float(p_one),
                expected_any_unique_twin_drawn=float(p_any_unique))


def load():
    rows = []
    for p in sorted(glob.glob(os.path.join(RUNS, "*.json"))):
        with open(p, encoding="utf-8") as f:
            rows.append(json.load(f))
    return rows


def main():
    with open(os.path.join(OUT, "s0_theory.json"), encoding="utf-8") as f:
        TH = json.load(f)["targets"]
    rows = load()
    if not rows:
        print("no runs yet")
        return
    with open(DECODER_CERT, encoding="utf-8") as f:
        decoder = json.load(f)
    leakage = split_audit()
    key = {(r["design"], r["target"], r["arm"], r["seed"], r["opt"]): r
           for r in rows}
    designs = [d for d in S.DESIGNS if any(r["design"] == d for r in rows)]
    opts = sorted({r["opt"] for r in rows})
    arms = [a for a in S.ARMS if any(r["arm"] == a for r in rows)]
    targets = [t for t in S.TARGETS if any(r["target"] == t for r in rows)]
    seeds = sorted({r["seed"] for r in rows})

    # ---- per (design, opt, arm, seed) control verdict --------------------
    def ctrl(d, a, s, o):
        """(passes, [(target, value)]) for THIS arm's own reachable control."""
        cs = ARM_CONTROL[a]
        if not cs:
            return None, []
        vals = []
        for t in cs:
            r = key.get((d, t, a, s, o))
            vals.append((t, r["final"]["R2"] if r else float("nan")))
        got = [v for _, v in vals if v == v]
        return (bool(got) and min(got) >= GATE), vals

    L = []
    W = L.append
    W("# The Sym^3 task -- results\n")
    W("Generated by `s2_sym3_report.py`, revised 2026-08-02 after two read-only "
      "external reviews.\n")

    # ---------------- 0. provenance --------------------------------------
    record_tags = {os.path.basename(p)[:-len(".json")] for p in
                   glob.glob(os.path.join(RUNS, "*.json"))}
    pred_tags = {os.path.basename(p)[:-len(".pred.npz")] for p in
                 glob.glob(os.path.join(RUNS, "*.pred.npz"))}
    phi_tags = {os.path.basename(p)[:-len(".phi.npy")] for p in
                glob.glob(os.path.join(RUNS, "*.phi.npy"))}
    secs = sum(r["seconds"] for r in rows)
    W("\n## 0. Provenance\n")
    W(f"- **{len(rows)} runs**, {secs/60:.1f} GPU-minutes of training summed over "
      f"runs; wall clock 186.3 min.")
    W(f"- {len(pred_tags)} prediction dumps ({len(pred_tags & record_tags)} "
      f"record-backed + {len(pred_tags - record_tags)} orphan); "
      f"{len(phi_tags)} pulled-back functionals ({len(phi_tags & record_tags)} "
      f"record-backed + {len(phi_tags - record_tags)} orphan).")
    W(f"- Grid: {len(designs)} designs x {len(opts)} optimisers x {len(arms)} "
      f"arms x {len(targets)} targets, seeds {seeds}.")
    orphan_artifacts = ([tag + ".pred.npz" for tag in sorted(pred_tags - record_tags)]
                        + [tag + ".phi.npy" for tag in sorted(phi_tags - record_tags)])
    if orphan_artifacts:
        W(f"- **Orphan artifacts with no run record: {orphan_artifacts}** -- left "
          f"over from a pre-grid smoke test whose tag had no optimiser suffix; "
          f"its `.json` was archived to `pilot_lr_sweeps/`, while both artifacts "
          f"remained. Ignore both.")
    W(f"- Pilot lr sweeps live in `pilot_lr_sweeps/` and are NOT part of the grid.")

    # ---------------- 1. the prediction ----------------------------------
    W("\n## 1. The exact prediction (`s0_sym3_theory.py`, no training)\n")
    W("A linear readout on a wedge in slots (1,2) sees the functional "
      "`x -> (I - tau12) x`; on slots (2,3), `x -> (I - tau23) x`.  tau12 and "
      "tau23 generate S3, so the two placements together span\n")
    W("```\n  im(I-tau12) + im(I-tau23) = ( fix(tau12) cap fix(tau23) )^perp "
      "= ( Sym^3 V )^perp\n```\n")
    W("and dually the symmetric channel spans `( Lambda^3 V )^perp`.  "
      "**Two adjacent linear wedge placements span exactly (Sym^3 V)^perp; the "
      "symmetric channel spans exactly (Lambda^3 V)^perp.**  S3 characters on "
      "V^(x)3 (17576): trivial 3276, sign 2600, standard 11700; "
      "dim im(I-tau12) = 2600 + 5850 = 8450 = 325*26; "
      "dim(U+W) = 8450+8450-2600 = 14300 = 17576-3276.\n")
    W("\n### Scope of the ceilings -- three different strengths\n")
    W("| ceiling | why | where it holds |")
    W("|---|---|---|")
    W("| **1.0** | `C` lies in the rowspace, so `C^T x = R F x` holds *pointwise* "
      "| every design, every input distribution |")
    W("| **0.0** | optimum is the zero predictor iff `C^T Sigma F^T = 0`; for an "
      "S3-invariant `Sigma` the isotypes are preserved and this is automatic "
      "| exactly for i.i.d. exchangeable slots (`sampled`) and for the uniform id "
      "grid; **approximately** on the hash-filtered id splits, which are not "
      "orbit-closed |")
    W("| **intermediate** (1/3, 3/4, 0.8136) | needs `Sigma = I` | **`sampled` "
      "only** -- withheld elsewhere in this report |")
    W("\nC orthogonal to the feature rowspace does NOT by itself force zero "
      "optimal R^2: an anisotropic `Sigma` can correlate orthogonal subspaces. "
      "An earlier draft of this report claimed distribution-independence and was "
      "wrong.\n")
    W("\n| target | sym frac | anti frac | std frac | wedge | sym | wedge12 | "
      "sym12 | both/full |")
    W("|---|---|---|---|---|---|---|---|---|")
    for t in targets:
        d = TH[t]
        nm = f"`{t}`" + (" *(dup)*" if t in DUP else "")
        W(f"| {nm} | {d['sym_frac']:.6f} | {d['anti_frac']:.6f} | "
          f"{d['standard_frac']:.6f} | **{d['R2max_wedge']:.4f}** | "
          f"**{d['R2max_sym']:.4f}** | {d['R2max_wedge12']:.4f} | "
          f"{d['R2max_sym12']:.4f} | 1.0000 |")
    W(f"\n**`delta273` and `f4xV273` are two bases of the SAME subspace** -- all "
      f"273 principal cosines 1.0; direct recomputation from the two saved raw "
      f"arrays gives relative projection residual 3.245e-08.  The equality was recorded in "
      f"`a10_delta_line.json` as `delta273|f4xV273: #cos~1 = 273` and not read "
      f"until now.  Forced by multiplicity: the **273** occurs once in "
      f"f4 (x) V = 26+273+1053, so im(O) and (V (x) f4)_273 cannot differ.  Their "
      f"cells are duplicated evidence, not independent.\n")
    W("Seven target names therefore cover **six** distinct subspaces.  The "
      "**273** has multiplicity 4 in V^(x)3; at an honest tolerance the four "
      "saved named arrays span 819 = 3x273 because two are the same copy "
      "(singular gap s[818]=0.49 -> s[819]=3.3e-8; "
      "a 1e-8 cut on float32 arrays inflates this to 1054).  **One copy of the "
      "273 inside the wedge span is unnamed and untested.**\n")

    # ---------------- 2. per-arm control ledger --------------------------
    W("\n## 2. Control ledger -- per design, optimiser, arm and seed\n")
    W(f"A cell is readable only if THAT ARM reaches its own reachable target "
      f"(ceiling 1.0) at the SAME design, optimiser and seed, at >= {GATE}.  A "
      f"single design-level gate is not sufficient: measured below, "
      f"`learnedwide/adam` passes on `wedge_lin` and `sym_lin` and fails on "
      f"`both_lin`.\n")
    W("\n| design | opt | arm | seed | control target(s) | value(s) | verdict |")
    W("|---|---|---|---|---|---|---|")
    readable = {}
    for d in designs:
        for o in opts:
            for a in arms:
                for s in seeds:
                    if (d, ARM_CONTROL[a][0] if ARM_CONTROL[a] else targets[0],
                            a, s, o) not in key and not any(
                            (d, t, a, s, o) in key for t in targets):
                        continue
                    ok, vals = ctrl(d, a, s, o)
                    readable[(d, o, a, s)] = ok
                    if ok is None:
                        v = "n/a"
                        verd = "NO CONTROL EXISTS"
                    else:
                        v = ", ".join(f"{t}={x:+.5f}" for t, x in vals)
                        verd = "readable" if ok else "**CONTROL FAILS**"
                    W(f"| {d} | {o} | `{a}` | {s} | "
                      f"{', '.join(ARM_CONTROL[a]) or '--'} | {v} | {verd} |")
    nfail = sum(1 for v in readable.values() if v is False)
    npass = sum(1 for v in readable.values() if v is True)
    nnone = sum(1 for v in readable.values() if v is None)
    W(f"\n**{nfail} of {nfail + npass} controlled (design, optimiser, arm, seed) "
      f"combinations fail their own control; {npass} pass.**  Another {nnone} "
      f"combinations have no reachable control. Cells under failed controls are "
      f"uninterpretable and excluded from agreement statistics; uncontrolled "
      f"`mlp_raw` cells are observations only.\n")

    # ---------------- 3. sampled: the confirmatory block -----------------
    W("\n## 3. `sampled` -- the confirmatory block\n")
    W("This is the only design where the closed-form ceiling is exact for every "
      "entry.  Measured, with the ceiling in brackets.\n")
    gaps = []
    for o in opts:
        W(f"\n### sampled / {o}\n")
        W("| arm | " + " | ".join(f"`{t}`" for t in targets) + " |")
        W("|---" * (len(targets) + 1) + "|")
        for a in arms:
            cells = []
            for t in targets:
                r = key.get(("sampled", t, a, 0, o))
                if r is None:
                    cells.append("--")
                    continue
                v = r["final"]["R2"]
                pk = PRED_KEY[a]
                if pk is None:
                    cells.append(f"{v:+.5f}")
                else:
                    p = TH[t][pk]
                    if readable.get(("sampled", o, a, 0)):
                        gaps.append((abs(v - p), o, a, t, v, p))
                    cells.append(f"{v:+.5f} ({p:.3f})")
            W(f"| `{a}` | " + " | ".join(cells) + " |")
    if gaps:
        g_named = np.array([x[0] for x in gaps])
        gaps_distinct = [x for x in gaps if x[3] != "f4xV273"]
        g = np.array([x[0] for x in gaps_distinct])
        W(f"\n**Agreement on `sampled`, readable linear cells after collapsing "
          f"the duplicate target: n={len(g)} distinct-subspace cells, max "
          f"|measured - ceiling| = {g.max():.5f}, median {np.median(g):.2e}, "
          f"{int((g < 0.05).sum())}/{len(g)} within 0.05.**  The uncollapsed "
          f"target-name ledger has n={len(g_named)} and "
          f"{int((g_named < 0.05).sum())}/{len(g_named)} within 0.05; it is "
          f"reported for traceability, not as independent evidence.\n")
        W("| |gap| | opt | arm | target | measured | ceiling |")
        W("|---|---|---|---|---|---|")
        for x in sorted(gaps_distinct, reverse=True)[:8]:
            W(f"| {x[0]:.5f} | {x[1]} | `{x[2]}` | `{x[3]}` | {x[4]:+.5f} | "
              f"{x[5]:.4f} |")

    # ---------------- 4. id designs --------------------------------------
    W("\n## 4. The id designs -- optimisation diagnostics, not compositional "
      "generalisation\n")
    W(f"The split holds out **ordered triples**, not S3 orbits: "
      f"{leakage['any_train_twin']} of {leakage['n_test']} test triples "
      f"(**{100*leakage['any_train_twin']/leakage['n_test']:.2f} %**) have some "
      f"distinct permutation classified as training, and "
      f"{leakage['mean_positional_train_perms']:.3f} of the 5 non-identity "
      f"permutation positions land in the train split on average "
      f"({leakage['mean_unique_train_twins']:.3f} distinct train twins after "
      f"collisions from repeated ids). With {leakage['n_draws']:,} gradient "
      f"examples against a {leakage['n_train']:,}-triple train split, P(a given "
      f"train triple was drawn) = {leakage['p_one_train_triple_drawn']:.5f}, so "
      f"**{100*leakage['expected_any_unique_twin_drawn']:.2f} %** of test items "
      f"are expected to have at least one distinct permuted twin actually sampled "
      f"(MLP runs draw fewer). Training ids were not recorded, so this is an "
      f"expectation, not a count.\n")
    W("These cells therefore measure **optimisation on held-out ordered "
      "triples**.  They are not orbit-held-out compositional generalisation and "
      "must not be described as such.  Only pointwise-reachable 1.0 ceilings are "
      "quoted.  An `[alg 0]` marker below records a zero S3 projection under an "
      "invariant population; it is **not** a ceiling for the hash-filtered split. "
      "Intermediate fractions are withheld.\n")
    W("\n`R2_seen` in the run records is **mislabelled**: it evaluates 8192 "
      "hash-approved train-split triples, of which only ~2.2 % were drawn during "
      "optimisation.  It is a held-in-split score, not a seen-examples score.\n")
    for d in [x for x in designs if x != "sampled"]:
        for o in opts:
            W(f"\n### {d} / {o}\n")
            W("| arm | seed | " + " | ".join(f"`{t}`" for t in targets) +
              " | control |")
            W("|---" * (len(targets) + 3) + "|")
            for a in arms:
                for s in seeds:
                    if not any((d, t, a, s, o) in key for t in targets):
                        continue
                    cells = []
                    for t in targets:
                        r = key.get((d, t, a, s, o))
                        if r is None:
                            cells.append("--")
                            continue
                        v = r["final"]["R2"]
                        pk = PRED_KEY[a]
                        if pk is not None and TH[t][pk] == 1.0:
                            cells.append(f"{v:+.5f} (pointwise 1)")
                        elif pk is not None and TH[t][pk] == 0.0:
                            cells.append(f"{v:+.5f} [alg 0]")
                        else:
                            cells.append(f"{v:+.5f}")
                    ok = readable.get((d, o, a, s))
                    W(f"| `{a}` | {s} | " + " | ".join(cells) + " | " +
                      ("ok" if ok else "**FAILS**" if ok is False else "n/a") +
                      " |")

    # ---------------- 5. nonlinear arms ----------------------------------
    W("\n## 5. The nonlinear arms -- what they do and do not show\n")
    W("**WITHDRAWN.**  An earlier statement of this campaign's read that the "
      "wedge features contain no information about a symmetric target is "
      "**false**.  For rank-one inputs the two placements generically determine "
      "the whole tensor:\n")
    W("```\n  (a^b)(x)c  gives [c] and span(a,b)\n"
      "  a(x)(b^c)  gives [a] and span(b,c)\n"
      "  span(a,b) cap span(b,c) = [b];  one scalar restores a(x)b(x)c\n```\n")
    dc = decoder["decoder"]
    sw = decoder["single_placement_witness"]
    W(f"The deterministic algebraic check `s0b_sym3_decoder.py` (certificate "
      f"`s0b_decoder_certificate.json`) reconstructs {decoder['n_trials']} "
      f"Gaussian triples at **max relative error "
      f"{dc['max_relative_tensor_error']:.3e}, median "
      f"{dc['median_relative_tensor_error']:.3e}**. So every target, symmetric included, "
      "has nonlinear information-theoretic R^2 = 1 almost surely, and a null "
      "from an MLP arm is an **optimisation/architecture** result only.\n")
    W(f"The single-placement arm is different: a fixed rotation of (a,b) inside "
      f"their own plane changes `(a^b)(x)c` by only "
      f"{sw['relative_feature_change']:.3e} relatively while moving the tensor "
      f"by {sw['absolute_tensor_change']:.5f} (relative "
      f"{sw['relative_tensor_change']:.5f}), so `wedge12_lin`'s null IS "
      f"information-theoretic.\n")
    W("\n| design | opt | arm | target | linear ceiling of its inputs | MLP R^2 | "
      "arm's own control | readable |")
    W("|---|---|---|---|---|---|---|---|")
    for d in designs:
        for o in opts:
            for a in ("wedge_mlp", "sym_mlp", "wedge_mlp_res"):
                for t in targets:
                    r = key.get((d, t, a, 0, o))
                    if r is None:
                        continue
                    ok, vals = ctrl(d, a, 0, o)
                    W(f"| {d} | {o} | `{a}` | `{t}` | "
                      f"{TH[t][MLP_INHERITS[a]]:.4f} | {r['final']['R2']:+.5f} | "
                      f"{', '.join(f'{x:+.4f}' for _, x in vals)} | "
                      f"{'ok' if ok else '**FAILS**'} |")

    # ---------------- 6. mlp_raw ----------------------------------------
    W("\n## 6. `mlp_raw` -- no reachable control exists for this arm\n")
    W("An MLP on `concat(a,b,c)` has full information by construction, so there "
      "is no target it is predicted to reach and none it is predicted to miss. "
      "It is reported as an unconstrained observation.\n")
    W("| design | opt | " + " | ".join(f"`{t}`" for t in targets) + " |")
    W("|---" * (len(targets) + 2) + "|")
    for d in designs:
        for o in opts:
            cs, any_ = [], False
            for t in targets:
                r = key.get((d, t, "mlp_raw", 0, o))
                cs.append(f"{r['final']['R2']:+.5f}" if r else "--")
                any_ = any_ or r is not None
            if any_:
                W(f"| {d} | {o} | " + " | ".join(cs) + " |")

    # ---------------- 7. optimiser ---------------------------------------
    W("\n## 7. Optimiser behaviour at the tested configuration\n")
    da, ds = [], []
    for (d, t, a, s, o), r in key.items():
        pk = PRED_KEY.get(a)
        if d != "sampled" or pk is None or s != 0 or not readable.get((d, o, a, s)):
            continue
        if abs(TH[t][pk]) > 1e-12:
            continue
        (da if o == "adam" else ds).append(r["final"]["R2"])
    if da and ds:
        W(f"- On exact-zero `sampled` cells under a passing control: "
          f"Adam n={len(da)}, mean {np.mean(da):+.6f}, worst {np.min(da):+.6f}; "
          f"SGD n={len(ds)}, mean {np.mean(ds):+.6f}, worst {np.min(ds):+.6f}.")
    W("\nAdam at linear-arm lr 1e-2 was **unstable** on this problem: the "
      "archived pilot `sampled/sym3/wedge_lin`, on a cell whose ceiling is "
      "exactly 0, fell to R^2 = -37.2 at step 500 of 8000, was at -32.3 at step "
      "1500 and ended at -0.092, and `learnedwide` at "
      "the same lr diverged to -7e8 before the anneal.  The grid therefore runs "
      "Adam at 3e-3.  **Pre-clipping gradient norms were not recorded, so no "
      "mechanism is asserted here** -- this is instability at a tested "
      "optimiser/lr configuration, not evidence that Adam creates signal.  A "
      "negative R^2 is not positive signal.  SGD does not train the id-design "
      "embedding tables at all (controls at -0.015 to -0.055), so those cells "
      "rest on Adam.\n")

    # ---------------- 8. zero cells --------------------------------------
    W("\n## 8. `sampled` cells whose ceiling is exactly zero, under a passing control\n")
    W("Only the exchangeable Gaussian design appears here. Algebraic-null cells "
      "from the hash-filtered id splits are listed in §4 but are deliberately not "
      "called zero-ceiling cells.\n")
    W("| design | opt | arm | target | R^2 | cos | pred RMS / label RMS |")
    W("|---|---|---|---|---|---|---|")
    zz = []
    for (d, t, a, s, o), r in sorted(key.items()):
        pk = PRED_KEY.get(a)
        if d != "sampled" or s != 0 or pk is None or abs(TH[t][pk]) > 1e-12:
            continue
        if not readable.get((d, o, a, s)):
            continue
        f = r["final"]
        zz.append(f["R2"])
        W(f"| {d} | {o} | `{a}` | `{t}` | {f['R2']:+.6f} | {f['cos']:+.5f} | "
          f"{f['pred_rms']/max(f['label_rms'],1e-12):.4f} |")
    if zz:
        zz = np.array(zz)
        W(f"\n{len(zz)} cells: max {zz.max():+.6f}, min {zz.min():+.6f}, "
          f"mean {zz.mean():+.6f}.")

    # ---------------- 9. the learned functional --------------------------
    W("\n## 9. What functional did each linear arm actually learn?\n")
    W("Phi is the readout pulled back to the model's slot coordinates in V^(x)3.  A wedge arm must have "
      "`sym_frac` = 0 whatever it is trained on -- that is the theorem acting on "
      "the weights, independent of any input distribution. Only eligible "
      "26-dimensional feature maps saved Phi: the grid has no Phi dump for "
      "`wedge12_lin`, `sym12_lin`, the 39-dimensional `learnedwide` arms, or the "
      "nonlinear arms. Learned-coordinate Phi is not directly comparable with "
      "the true-carrier target C.\n")
    W("\n| design | opt | arm | target | ||Phi||^2 | sym frac | anti frac | "
      "std frac | coordinates | comparable to C | rel err vs C |")
    W("|---|---|---|---|---|---|---|---|---|---|---|")
    for (d, t, a, s, o), r in sorted(key.items()):
        lf = r.get("learned_functional")
        if s != 0 or not lf or "error" in lf:
            continue
        comparable = bool(lf.get("comparable_to_C", False))
        coordinates = "true carrier" if comparable else "learned/model slot"
        rel = f"{lf['rel_err_vs_C']:.4f}" if comparable else "n/a"
        W(f"| {d} | {o} | `{a}` | `{t}` | {lf['norm2_Phi']:.4f} | "
          f"{lf['sym_frac']:.2e} | {lf['anti_frac']:.2e} | "
          f"{lf['standard_frac']:.2e} | {coordinates} | "
          f"{'yes' if comparable else 'no'} | {rel} |")

    # ---------------- 10. seeds ------------------------------------------
    W("\n## 10. Seed spread on the decisive pair\n")
    W("| design | opt | arm | target | " + " | ".join(f"s{s}" for s in seeds) +
      " | spread |")
    W("|---" * (len(seeds) + 5) + "|")
    for d in designs:
        for o in opts:
            for a in ("wedge_lin", "sym_lin", "both_lin"):
                for t in ("sym3", "lam3"):
                    vs = [key.get((d, t, a, s, o)) for s in seeds]
                    if any(v is None for v in vs):
                        continue
                    v = [x["final"]["R2"] for x in vs]
                    W(f"| {d} | {o} | `{a}` | `{t}` | " +
                      " | ".join(f"{x:+.5f}" for x in v) +
                      f" | {max(v)-min(v):.5f} |")

    txt = "\n".join(L) + "\n"
    p = os.path.join(REPORTS, "SYM3_TASK_RESULTS.md")
    with open(p, "w", encoding="utf-8") as f:
        f.write(txt)
    with open(os.path.join(OUT, "s2_summary.json"), "w", encoding="utf-8") as f:
        json.dump(dict(n_runs=len(rows),
                       artifact_counts=dict(records=len(record_tags),
                                            predictions=len(pred_tags),
                                            record_backed_predictions=len(pred_tags & record_tags),
                                            pulled_back_functionals=len(phi_tags),
                                            record_backed_functionals=len(phi_tags & record_tags),
                                            orphan_artifacts=orphan_artifacts),
                       control_counts=dict(passing=npass, failing=nfail,
                                           uncontrolled=nnone,
                                           controlled=npass + nfail),
                       sampled_agreement=dict(
                           target_name_cells=len(g_named) if gaps else 0,
                           target_name_within_0p05=int((g_named < 0.05).sum()) if gaps else 0,
                           distinct_subspace_cells=len(g) if gaps else 0,
                           distinct_subspace_within_0p05=int((g < 0.05).sum()) if gaps else 0,
                           max_abs_gap=float(g.max()) if gaps else None,
                           median_abs_gap=float(np.median(g)) if gaps else None),
                       split_audit=leakage,
                       decoder_certificate=os.path.basename(DECODER_CERT),
                       readable={f"{d}/{o}/{a}/s{s}": v
                                 for (d, o, a, s), v in readable.items()},
                       duplicate_targets=list(DUP),
                       cells={f"{d}/{o}/{a}/{t}/s{s}": key[(d, t, a, s, o)]["final"]
                              for (d, t, a, s, o) in key}), f, indent=1)
    print(f"wrote {p}  ({len(txt)} bytes, {len(rows)} runs, "
          f"{nfail}/{nfail+npass} controlled combinations fail; "
          f"{nnone} uncontrolled)")


if __name__ == "__main__":
    main()
