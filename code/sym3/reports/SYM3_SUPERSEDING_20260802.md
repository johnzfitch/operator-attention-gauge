# The Sym³ task — superseding report

**2026-08-02.** Supersedes the Sym³ material in `MASTER_RESULTS_20260801.md` §5 and
in `papers/SUPERSEDING_PAPER_FINDINGS_20260801.md` §III.2. Written after two
read-only external review passes over the completed 552-run grid. It separates, in
this order: the exact linear theorem; the sampled Gaussian confirmation; the
learned-design optimisation diagnostics; the withdrawn claims; and what is deferred
to an orbit-closed rerun.

Provenance: 552 runs, 186.3 min wall clock, `raw/s1_sym3/runs/` (552 records; 553
prediction dumps = 552 record-backed + one orphan; 273 pulled-back functionals =
272 record-backed + one orphan, both named in §8). Cell
tables in `reports/SYM3_TASK_RESULTS.md`. Generators `s0_sym3_theory.py`,
`s1_sym3_task.py`, `s2_sym3_report.py`.

---

## 1. The exact linear theorem

A linear readout on a wedge in slots (1,2) sees the functional `x ↦ (I − τ₁₂)x`;
on slots (2,3), `x ↦ (I − τ₂₃)x`. τ₁₂ and τ₂₃ generate S₃, so the two placements
together span

```
im(I−τ₁₂) + im(I−τ₂₃) = ( fix τ₁₂ ∩ fix τ₂₃ )^⊥ = ( Sym³V )^⊥
```

and dually the symmetric channel spans `( Λ³V )^⊥`.

> **Two adjacent linear wedge placements span exactly (Sym³V)^⊥. Consequently they
> cannot represent a totally symmetric trilinear functional — including the
> polarised cubic face term — by a linear readout.**

S₃ characters on V^⊗3 (17576): trivial 3276, sign 2600, standard 11700.
dim im(I−τ₁₂) = 2600 + 5850 = 8450 = 325·26 ✓.
dim(U+W) = 8450 + 8450 − 2600 = 14300 = 17576 − 3276 ✓.
Projector identities `P_sym(I−τ)= 0` etc. at 1.48e-16; idempotency at 6.7e-16.

This **replaces** the campaign's earlier framing. The obstruction is not about the
**273** and it is not an F₄ statement. It is an S₃ / linear-access statement about
V^⊗3, and the **273** version is a corollary of it.

### 1.1 The cubic face term — the surviving connection

The **273**-specific bridge is dead (face-term **273** component 3.89e-28,
`a14_cubic_face_isotype.py`). A narrower one survives, and the paragraph that used
to stand at `MASTER_RESULTS_20260801.md` §5 denied it. The polarised face term
2Re(x·y·z), as a functional on V^⊗3:

| quantity | value |
|---|---|
| totally-symmetric fraction | **1.000000000000** |
| totally-antisymmetric fraction | 0.0 |
| standard-isotype fraction | 5.0e-16 |
| **R² ceiling, two-slot linear wedge** | **4.996e-16 — exactly zero** |
| R² ceiling, symmetric channel | 1.000000 |

The face term is a symmetric trilinear form, so its coefficient tensor lies wholly
in Sym³V, which the linear wedge misses in full. **This is an S₃/linear-access
result, not the F₄ production–consumption mechanism either paper names, and it does
not extend to nonlinear heads (§5).**

### 1.2 Scope of the ceilings — three different strengths

| ceiling | why | where it holds |
|---|---|---|
| **1.0** | `C` in the rowspace ⇒ `Cᵀx = RFx` **pointwise** | every design, every input distribution |
| **0.0** | optimum is the zero predictor iff `CᵀΣFᵀ = 0`; an S₃-invariant Σ preserves the isotypes, making this automatic | exactly for i.i.d. exchangeable slots (`sampled`) and for the uniform id grid (Σ = M⊗M⊗M); **approximately** on the hash-filtered id splits, which are not orbit-closed |
| **intermediate** (1/3, 3/4, 0.8136) | needs Σ = I | **`sampled` only** |

`C ⊥ rowspace(F)` does **not** by itself force zero optimal R²: an anisotropic Σ
can correlate orthogonal subspaces. A draft of this analysis claimed
distribution-independence and was wrong.

### 1.3 Target inventory — six subspaces, not seven

`delta273` and `f4xV273` are **two bases of the same subspace**: 273/273 principal
cosines 1.0, direct raw-array projection residual 3.245e-08. This is forced — the **273** occurs
once in f4⊗V = 26+273+1053, so im(𝒪) and (V⊗f4)₂₇₃ cannot differ. It was recorded
in `a10_delta_line.json` as `delta273|f4xV273: #cos~1 = 273` and went unread. Their
cells are duplicated evidence and must not be counted as independent.

The **273** has multiplicity 4 in V^⊗3, but at an honest tolerance the four saved
named arrays span 819 = 3×273 because two arrays represent the same copy (singular
gap s[818]=0.49 → s[819]=3.3e-8; a 1e-8 cut on
float32 arrays inflates this to 1054 — the same tolerance hazard recorded twice
before in this campaign). **One copy of the 273 inside the wedge span is unnamed
and untested.**

---

## 2. Sampled Gaussian confirmation

The only design where every closed-form entry is exact. Measured, ceiling in
brackets, SGD lr 0.03, 8000 steps:

| arm | `sym3` | `lam3` | `delta273`* | `rand273` | `symfull273` | `antifull273` |
|---|---|---|---|---|---|---|
| `wedge_lin` | −0.01921 (0.000) | +1.00000 (1.000) | +0.99995 (1.000) | +0.80924 (0.814) | −0.01948 (0.000) | +1.00000 (1.000) |
| `wedge12_lin` | −0.01087 (0.000) | +1.00000 (1.000) | +0.74869 (**0.750**) | +0.47529 (0.481) | −0.01095 (0.000) | +1.00000 (1.000) |
| `sym12_lin` | +1.00000 (1.000) | −0.01183 (0.000) | +0.24486 (**0.250**) | +0.51349 (0.519) | +1.00000 (1.000) | −0.01236 (0.000) |
| `sym_lin` | +1.00000 (1.000) | −0.02071 (0.000) | +0.32403 (**0.333**) | +0.84852 (0.852) | +1.00000 (1.000) | −0.02117 (0.000) |
| `both_lin` | +1.00000 | +1.00000 | +1.00000 | +1.00000 | +1.00000 | +1.00000 |
| `full_lin` | +1.00000 | +1.00000 | +1.00000 | +1.00000 | +1.00000 | +1.00000 |
| `wedge_pad_lin` | −0.02683 (0.000) | +1.00000 (1.000) | +0.99999 (1.000) | +0.80804 (0.814) | −0.02703 (0.000) | +1.00000 (1.000) |

\* `f4xV273` column omitted — identical subspace, identical numbers to 5 decimals.

**Agreement across both optimisers after collapsing the duplicate target: n = 84
readable distinct-subspace linear cells, max |measured − ceiling| = 0.07484,
median 4.32e-05, 78/84 within 0.05.** The uncollapsed target-name ledger has 98
cells and 92/98 within 0.05; it is retained for traceability, not treated as
independent evidence. The six
largest gaps are all Adam on zero-ceiling cells (§6). The non-trivial fractions —
3/4 and 1/4 for a single placement on the Jacobiator copy, 1/3 for the symmetric
channel, 0.481/0.519/0.814/0.852 for a generic subspace — are reproduced to 3–4
decimals by training that had no access to them.

Three seeds on the decisive pair, `sampled/sgd`: `wedge_lin/lam3` spread 0.00000,
`wedge_lin/sym3` spread ≤ 0.002.

`symfull273` and `antifull273` — generic 273-dim subspaces of the *full* Sym³V and
Λ³V — behave identically to `sym3` and `lam3`. That is the direct evidence that the
obstruction is about total symmetry and not about the **273**.

---

## 3. Learned-design diagnostics

**These are optimisation results on held-out ordered triples. They are not
orbit-held-out compositional generalisation and must not be described as such.**

The split hashes the flat index `i·V² + j·V + k`, so permutations of a test triple
receive independent verdicts. Measured on the actual split: **8161/8192 = 99.62 %**
of test triples have some permutation classified as training, and **3.490** of the
5 non-identity permutations land in the train split on average. With 8000 × 256 =
2,048,000 gradient examples against a 93,952,138-triple train split,
P(a given train triple was drawn) = 0.02156. After collapsing collisions from
repeated ids, the test items have 3.483 distinct train-split permutation twins on
average, so **7.29 %** are expected to have at least one distinct permuted twin
actually sampled. (Using the five permutation positions without deduplication gives
7.30 %.) Training ids were not recorded, so this is an expectation, not a count;
MLP runs draw fewer.

`R2_seen` in the run records is **mislabelled**. It evaluates 8192 hash-approved
train-split triples of which only ~2.2 % were drawn during optimisation. It is a
held-in-split score, not a seen-examples score.

What is readable, Adam, three seeds:

| design | arm | reachable control | opposite-channel cell |
|---|---|---|---|
| `learned` (emb 26) | `wedge_lin` | lam3 = +1.00000 / +1.00000 / +1.00000 | sym3 ≈ −0.00015 |
| `learned` | `sym_lin` | sym3 = +1.00000 / +1.00000 / +1.00000 | lam3 ≈ −0.00015 |
| `learnedwide` (wedge at 39 dims) | `wedge_lin` | lam3 = +0.99999 | sym3 = −0.00016 |
| `learnedwide` | `sym_lin` | sym3 = +1.00000 | lam3 ≈ −0.0002 |
| `fixed_true` (frozen carriers, SGD) | `wedge_lin` | lam3 = +0.99999 | sym3 = −0.01551 |

So a model that learns its own 26- or 39-dimensional representation from scratch,
with the true carriers never shown, still lands on the predicted split. That is the
representation-independence question answered as far as this split allows.

**Control failures — 45 of 92 controlled (design, optimiser, arm, seed)
combinations; 47 pass, and 4 `mlp_raw` combinations have no reachable control.** A
single design-level gate was inadequate and the first version of the aggregator
used one. Concretely:

| cell | measured | note |
|---|---|---|
| `learned/adam/both_lin/lam3` | −0.00017 / **+1.00000** / −0.00014 | succeeds in 1 of 3 seeds |
| `learnedwide/adam/both_lin` | lam3 −0.00017, sym3 −0.00015 | fails although `wedge_lin` and `sym_lin` both pass at the same design/opt |
| `fixed_true/adam/both_lin` | lam3 +0.67863, sym3 +0.68659 | below gate |
| `learned64` (all opts) | control ≈ −0.0002 | never trains |
| learned MLP arms | wedge_mlp/lam3 −0.00017, sym_mlp/sym3 −0.00013 | never train |
| all id designs / SGD | −0.015 to −0.055 | SGD does not train an embedding table |

`learned64` is additionally **not a larger representation class**: a free embedding
table composed with any shared per-slot map, linear or nonlinear, still yields one
arbitrary 26-vector per entity — the same attainable channel table as a direct
512×26 embedding. The code comment claiming otherwise is wrong. Only `learnedwide`,
whose wedge runs at 39 dimensions, changes the channel representation.

---

## 4. What the pulled-back functionals show

For every **saved, readable** linear-arm Φ, the readout pulled back to the model's
slot coordinates in V^⊗3 has
`sym_frac` at machine zero on wedge arms and `anti_frac` at machine zero on
symmetric arms — regardless of which target the arm was trained on. That is the
theorem acting on the weights themselves, with no input distribution involved, and
it is the cleanest single confirmation in the grid. Coverage is incomplete: no Φ
was saved for `wedge12_lin`, `sym12_lin`, the 39-dimensional `learnedwide` arms, or
nonlinear arms. For learned coordinates the raw record sets `comparable_to_C=false`;
`rel_err_vs_C` is therefore not an interpretable target-space error and is now
reported as n/a.

---

## 5. Withdrawn

**5.1 "The wedge features contain no information about a symmetric target."
FALSE.** For rank-one inputs the two placements generically determine the whole
tensor:

```
(a∧b)⊗c  gives [c] and span(a,b)
a⊗(b∧c)  gives [a] and span(b,c)
span(a,b) ∩ span(b,c) = [b];  one scalar restores a⊗b⊗c
```

The deterministic `s0b_sym3_decoder.py` check, recorded in
`raw/s1_sym3/s0b_decoder_certificate.json`, reconstructs 100 Gaussian triples at
**max relative error 1.553e-15, median 6.950e-16**. Every target, symmetric included, has nonlinear
information-theoretic R² = 1 almost surely.

The correct statement about the MLP arms is therefore only:

> This particular two-hidden-layer MLP learned the linearly reachable control
> (`sampled/adam/wedge_mlp/lam3` = +0.96638) and did not learn the nonlinear
> inverse needed for the symmetric target (`sym3` = −0.00012).

That is an architecture/optimisation observation. It is not an impossibility
result and no amount of retraining could make it one.

**One exception.** The *single*-placement arm does lose information: the certificate's
fixed rotation of (a,b) inside their own plane changes `(a∧b)⊗c` by only 1.592e-16
relatively while the tensor moves by 78.02081 (relative 0.94014).
`wedge12_lin`'s null is information-theoretic; `wedge_lin`'s is not.

**5.2 The 273-specific cubic attribution.** Withdrawn (§1.1). Face-term **273**
component 3.89e-28. Replaced by the total-symmetry statement.

**5.3 Distribution-independence of the zero ceilings.** Withdrawn (§1.2). Holds for
S₃-invariant populations, not for every distribution.

**5.4 "Adam manufactures signal."** Overstated. A negative R² is not positive
signal, and pre-clipping gradient norms were not recorded, so no mechanism is
asserted. The measurable fact: **Adam was unstable at the tested optimiser/lr
configuration.** At linear-arm lr 1e-2 the archived pilot `sampled/sym3/wedge_lin`,
on a cell whose ceiling is exactly 0, fell to R² = −37.2 at step 500 of 8000, was
at −32.3 at step 1500 and ended at −0.092 (run record
`records/pilot_lr_sweeps/sampled__sym3__wedge_lin__s0.json`; until 27 December 2026
this sentence gave only the value −32.3, as "mid-run");
`learnedwide` at the same lr diverged to −7e8 before the anneal. The grid
runs Adam at 3e-3. On exact-zero `sampled` cells under a passing control the two optimisers
now sit at comparable floors, and the six worst gaps in §2 are Adam's.

**5.5 `delta273` and `f4xV273` as independent evidence.** Withdrawn (§1.3).

**5.6 The seven-target inventory as covering the four copies of the 273.** It
covers three. One copy inside the wedge span is unnamed and untested.

---

## 6. Ledger of instrument defects found in this grid

| defect | status |
|---|---|
| split holds out ordered triples, not S₃ orbits | **open** — needs a rerun, not a re-analysis |
| `R2_seen` mislabelled | **open** — cosmetic in the records, corrected in prose here |
| training ids not recorded | **open** — the 7.29 % figure is an expectation, not a count |
| design-level readability gate | **fixed** in `s2_sym3_report.py`, now per (design, opt, arm, seed) |
| Gaussian ceilings applied off-design | **fixed** — intermediate fractions withheld outside `sampled` |
| duplicate targets counted twice | **fixed** — flagged in the report |
| learned-coordinate `rel_err_vs_C` printed as comparable | **fixed** — now n/a where `comparable_to_C=false` |
| orphan inventory counted only `.pred.npz` | **fixed** — the matching `.phi.npy` orphan is now counted too |
| pre-clip gradient norms not recorded | **open** |
| model checkpoints not saved | **open** — so the orbit question cannot be answered by re-evaluation |

---

## 7. Deferred to an orbit-closed rerun

Do not retrain to chase §5.1 — it cannot be repaired by training. The rerun is only
needed if the representation-independence conclusion is wanted at full strength.
A defensible minimal design:

- two targets: one totally symmetric — preferably the **actual polarised cubic face
  term**, which §1.1 shows is the interesting one — and Λ³ as the reachable control;
- `wedge_lin`, `sym_lin`, `both_lin`;
- entire unordered S₃ orbits assigned to train or test, evaluated with all
  permutations together;
- one pre-registered optimiser, then three seeds;
- saved checkpoints, code and target hashes, pre-clip gradient norms, recorded
  training ids, and actual-seen versus held-out evaluation kept distinct.

Add `wedge_mlp` only if the claim is explicitly about whether that architecture
learns the nonlinear inverse, paired with its own reachable MLP control and with
the algebraic decoder of §5.1 as the benchmark it is being measured against.

---

## 8. Packet status

**The 2026-08-01 proof packet is superseded and must not be released.** Its stale
copies and incomplete inventory are retained only as history. A clean replacement
now exists at `dumpsite/clifford_f4_PROOF_PACKET_20260802/`:

- it includes the completed `s0`/`s0b`/`s1`/`s2` sources, the 552-run reports, the
  decoder certificate, and all corrected live report/paper-note copies;
- `c1_aggregate.py` compiles; all 37 producing scripts/dependencies in
  `reports/MANIFEST.json` have `syntax_ok=true`;
- `scripts/_BROKEN_SCRIPTS.txt` is itself in `MANIFEST_SHA256.txt` and records
  `(none)`;
- the clean manifest has 2,647 entries: 1,099 copied and 1,548 referenced; an
  independent pass rehashed every copied file and found no missing, mismatched, or
  unlisted file;
- the packet's artifact-only `VERIFY.py` passes **93/93** checks, including an
  explicit check that `delta273` and `f4xV273` are the same saved subspace.

No training was rerun. The scientific limitations in §§3, 6 and 7 remain open and
are not release-engineering defects.

Orphan artifacts, for the record: `runs/sampled__sym3__wedge_lin__s0.pred.npz` and
`runs/sampled__sym3__wedge_lin__s0.phi.npy` have no run record. They are from a
pre-grid smoke test whose tag had no optimiser suffix; its `.json` was archived to
`pilot_lr_sweeps/` and both array artifacts were left behind. Ignore both.
