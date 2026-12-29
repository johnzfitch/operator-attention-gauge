"""sym3_verify.py --- the claims of sec:sym3, recomputed from the shipped run records.

Reads only records/s0_theory.json (the closed-form ceilings and projector
identities) and records/runs/*.json (the 552 run records of the grid; one JSON per
run, with its arm, target, design, optimizer, seed and final held-out R^2).  It needs
neither torch nor the training code: the training scripts are in scripts/ for
reference (s1_sym3_task.py needs torch and the 273-dimensional target bases of the
a10 computation, which are not shipped).  Definitions follow scripts/s2_sym3_report.py:
a cell is readable only if the same arm, at the same design, optimizer and seed,
reaches R^2 >= 0.9 on its own reachable control target (ceiling 1); the targets
delta273 and f4xV273 are one subspace in two bases and are counted once.
Run from this directory:  python sym3_verify.py
"""
import glob
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TH = json.load(open(os.path.join(HERE, "records", "s0_theory.json"), encoding="utf-8"))
T = TH["targets"]
rows = [json.load(open(p, encoding="utf-8"))
        for p in sorted(glob.glob(os.path.join(HERE, "records", "runs", "*.json")))]
key = {(r["design"], r["target"], r["arm"], r["seed"], r["opt"]): r for r in rows}

PRED = {"wedge_lin": "R2max_wedge", "sym_lin": "R2max_sym", "wedge12_lin": "R2max_wedge12",
        "sym12_lin": "R2max_sym12", "both_lin": "R2max_both", "full_lin": "R2max_full",
        "wedge_pad_lin": "R2max_wedge_pad"}
CONTROL = {"wedge_lin": ["lam3"], "wedge12_lin": ["lam3"], "wedge_pad_lin": ["lam3"],
           "wedge_mlp": ["lam3"], "wedge_mlp_res": ["lam3"], "sym_lin": ["sym3"],
           "sym12_lin": ["sym3"], "sym_mlp": ["sym3"], "both_lin": ["lam3", "sym3"],
           "full_lin": ["lam3", "sym3"], "mlp_raw": []}
GATE = 0.90

print("run records:", len(rows))
print("designs:", sorted({r["design"] for r in rows}))
print("arms:", sorted({r["arm"] for r in rows}))

# ---- control gate over every (design, optimizer, arm, seed) with a control
readable = {}
for (d, t, a, s, o) in key:
    cs = CONTROL.get(a, [])
    if not cs or (d, o, a, s) in readable:
        continue
    vals = [key[(d, c, a, s, o)]["final"]["R2"] for c in cs if (d, c, a, s, o) in key]
    readable[(d, o, a, s)] = bool(vals) and min(vals) >= GATE
nfail = sum(1 for v in readable.values() if not v)
print("controlled combinations: %d; failing their control: %d; passing: %d"
      % (len(readable), nfail, len(readable) - nfail))
fails = sorted(k for k, v in readable.items() if not v)
by = {}
for d, o, a, s in fails:
    by.setdefault((d, o), []).append(a)
for (d, o), arms in sorted(by.items()):
    print("   fail: design %-12s opt %-4s %d combination(s): %s" % (d, o, len(arms), sorted(set(arms))))

# ---- agreement on the sampled design, readable linear cells, duplicate collapsed
gaps = []
for (d, t, a, s, o), r in key.items():
    if d != "sampled" or s != 0 or a not in PRED or t == "f4xV273":
        continue
    if readable.get((d, o, a, s)):
        gaps.append(abs(r["final"]["R2"] - T[t][PRED[a]]))
g = np.array(gaps)
print("sampled design, readable linear cells (duplicate target counted once): n = %d,"
      " max |measured - ceiling| = %.4f, median %.1e, %d within 0.05"
      % (len(g), g.max(), np.median(g), int((g < 0.05).sum())))

# ---- Table 2: sampled design, SGD, seed 0
cols = [("sym3", "273 in Sym^3"), ("lam3", "273 in Lambda^3"),
        ("delta273", "273 in V(x)f4"), ("rand273", "random")]
print("Table 2 (sampled, SGD, seed 0): measured R^2 (ceiling)")
for a in ["wedge_lin", "wedge12_lin", "sym12_lin", "sym_lin", "both_lin", "full_lin",
          "wedge_pad_lin"]:
    cells = []
    for t, _ in cols:
        r = key.get(("sampled", t, a, 0, "sgd"))
        cells.append("--" if r is None else "%+.3f (%.3f)" % (r["final"]["R2"], T[t][PRED[a]]))
    print("   %-14s %s" % (a, "  ".join(cells)))

# ---- composition of the V (x) f4 target and the projector identities
t = T["delta273"]
print("V(x)f4 target isotype fractions: sym %.6f, sign %.6f, standard %.6f"
      % (t["sym_frac"], t["anti_frac"], t["standard_frac"]))
pid = TH["projector_identities"]
print("projector identities (prop:linaccess): max residual %.1e" % max(pid.values()))

# ---- the six largest gaps on the sampled design (which optimizer, which ceiling)
cells = []
for (d, t, a, s, o), r in key.items():
    if d != "sampled" or s != 0 or a not in PRED or t == "f4xV273":
        continue
    if readable.get((d, o, a, s)):
        cells.append((abs(r["final"]["R2"] - T[t][PRED[a]]), o, a, t, T[t][PRED[a]], r["final"]["R2"]))
cells.sort(reverse=True)
print("six largest gaps (sampled, readable): " + "; ".join(
    "%s %s/%s ceiling %.0f R^2 %+.3f" % (o, a, t, c, m) for _, o, a, t, c, m in cells[:6]))

# ---- seed spread on the cells run at seeds 0, 1, 2 (readable at every seed)
spread = []
for (d, t, a, s, o) in key:
    if s != 0:
        continue
    k3 = [(d, t, a, ss, o) for ss in (0, 1, 2)]
    if all(k in key for k in k3) and all(readable.get((d, o, a, ss), False) for ss in (0, 1, 2)):
        v = [key[k]["final"]["R2"] for k in k3]
        spread.append(max(v) - min(v))
print("seed spread over seeds 0,1,2: %d readable cells, max %.4f" % (len(spread), max(spread)))

# ---- learned entity representations with Adam (26-dim table and 39-dim wedge)
for d in ("learned", "learnedwide"):
    out = []
    for a, own, other in (("wedge_lin", "lam3", "sym3"), ("sym_lin", "sym3", "lam3")):
        r1, r2 = key.get((d, own, a, 0, "adam")), key.get((d, other, a, 0, "adam"))
        if r1 and r2:
            out.append("%s: control %s %+.4f, opposite %s %+.4f"
                       % (a, own, r1["final"]["R2"], other, r2["final"]["R2"]))
    print("design %-11s adam, seed 0: %s" % (d, "; ".join(out)))

# ---- the alternating MLP on the sampled design under Adam
r1, r2 = key.get(("sampled", "lam3", "wedge_mlp", 0, "adam")), key.get(("sampled", "sym3", "wedge_mlp", 0, "adam"))
print("sampled wedge_mlp adam: control lam3 %+.4f, symmetric target sym3 %+.4f"
      % (r1["final"]["R2"], r2["final"]["R2"]))

# ---- pulled-back functionals, where the readout was saved
lf = [r for r in rows if r.get("learned_functional")]
arms_saved = sorted({r["arm"] for r in lf})
designs_saved = sorted({r["design"] for r in lf})
ws = [r["learned_functional"]["sym_frac"] for r in lf if r["arm"] in ("wedge_lin", "wedge_pad_lin")]
sa = [r["learned_functional"]["anti_frac"] for r in lf if r["arm"] == "sym_lin"]
print("saved readouts: %d runs, arms %s, designs %s" % (len(lf), arms_saved, designs_saved))
print("   max sym_frac on alternating arms %.1e (%d runs); max anti_frac on symmetric arms %.1e (%d runs)"
      % (max(ws), len(ws), max(sa), len(sa)))

# ---- split audit and decoder certificate (from the campaign summary)
S2 = json.load(open(os.path.join(HERE, "records", "s2_summary.json"), encoding="utf-8"))
sa_ = S2["split_audit"]
print("split audit: %d of %d test triples (%.2f%%) have a permutation in the train split"
      % (sa_["any_train_twin"], sa_["n_test"], 100.0 * sa_["any_train_twin"] / sa_["n_test"]))
DC = json.load(open(os.path.join(HERE, "records", "s0b_decoder_certificate.json"), encoding="utf-8"))
print("decoder certificate: max relative tensor error %.1e over %d Gaussian triples"
      % (DC["decoder"]["max_relative_tensor_error"], DC["n_trials"]))

# ---- off the sampled design: control-passing cells that are not ceiling cells
for a, t, c in (("wedge_lin", "sym3", "lam3"), ("sym_lin", "lam3", "sym3")):
    r, rc = key[("fixed_true", t, a, 0, "adam")], key[("fixed_true", c, a, 0, "adam")]
    print("fixed_true adam %s: control %s %+.4f; %s %+.4f (algebraic value %.0f)"
          % (a, c, rc["final"]["R2"], t, r["final"]["R2"], T[t][PRED[a]]))

# ---- the archived learning-rate pilot (Adam, the script default, at lr 1e-2)
PL = json.load(open(os.path.join(HERE, "records", "pilot_lr_sweeps", "sampled__sym3__wedge_lin__s0.json"),
                    encoding="utf-8"))
curve = [(e["step"], e["R2"]) for e in PL["curve"]]
smin = min(curve, key=lambda z: z[1])
s1500 = dict(curve).get(1500)
print("pilot sampled/sym3/wedge_lin, lr %g, %d steps: lowest R^2 %.2f at step %d; R^2 %.2f at step 1500;"
      " final %.3f (ceiling %.0f)" % (PL["lr"], PL["steps"], smin[1], smin[0], s1500,
                                      PL["final"]["R2"], T["sym3"][PRED["wedge_lin"]]))
