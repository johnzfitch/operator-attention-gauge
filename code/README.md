# Code packet: "When is operator-valued attention more than scalar attention?"

Every number in the note's text, and every value in the verification table below, is
printed by one of the scripts below; each script's saved run is `<script>_output.txt`
beside it. The note's Section 7 is a short summary that points here. The
verification table, the artifact list and the full account of the Sym3 experiment
are in this file.

The proofs in the note do not depend on these computations. They are there to catch
errors in the statements and to show that the hypotheses cannot be dropped.

Run everything from this directory:

    python run_all.py

It runs each script from its own directory, rewrites every `*_output.txt`, rewrites
`../figs/fig_gauge.pdf`, and prints one line per script with its exit status. The saved
outputs were produced with Python 3.14.6, numpy 2.5.0 and scipy 1.18.0.

| script | what it checks | table key |
|---|---|---|
| `general_bundle_checks.py` | Every statement of Sections 2-5 on random maps that come from no carrier: exact rational arithmetic (`fractions`) where no exponential is involved, double precision for the role-gauge covariance and the leading-curvature and quartic-score expansions; the counterexamples of Remark 3.5; Example 2.1 (one head with a constant value map is role-complete flat, a two-head mixture is not); Remark 5.5 (the left-only family is role-complete flat on a flat family). Standard library, numpy, scipy. Seed 20261014. | G |
| `gauge_checks.py` | The Albert-carrier rows: Lemma 3.2 and Proposition 3.3 on 27-dimensional maps, Lemma 5.2 on the edge operators and context gauges of the Albert layer, the data of FIG. 2, Example 3.9 (F4 holonomy with a three-dimensional fixed space), Proposition 3.10. Copied verbatim, with seeds and code paths, from `block_rows.py` of the unified manuscript's packet (`transporter-attention-r13/code/`); its printed numbers equal the corresponding lines of `block_rows_output.txt` there. Seed 20260809. | A |
| `fig_gauge.py` | FIG. 2 (`../figs/fig_gauge.pdf`) and the quantities its caption quotes; the plotting function is copied from `fig_plates.py` of the unified manuscript's packet, same seed (20260809). Needs LuaLaTeX and my Etch & Sketch style kit, which is not public (the environment variable `ES_KIT` names its `python` folder). | F |
| `normal_form_checks.py` | Round 5: the normal form, the negative-loop example, the head-width proposition, every matrix of the multi-head examples and the commutator determinants, two-head commutation, the projective score series, the frame example of Section 6, the p/q cancellation at leading order. sympy (exact) and numpy/scipy. Seed 20261015. | N |
| `sym3/sym3_verify.py` | Every number of Section 6 and of the Sym3 account below, recomputed from the 552 shipped run records in `sym3/records/`. | V |
| `sym3/sym3_ceilings.py` | Every ceiling of Section 6 from scratch (S3 isotype dimensions of V(x)V(x)V at dim V = 26, projector identities, the 273 inside V (x) f4 from the F4 Casimir of V (x) f4, of dimension 1352 = 26 + 273 + 1053, the random targets from seed 0), matched to the recorded ceilings to 6.1e-11. Imports `../albert_num.py`. | C |

Libraries: `albert_exact.py` (the Albert algebra over Q from Cayley-Dickson doubling, in
packed coordinates (a1, a2, a3, a, b, c) with trace-form Gram diag(1, 1, 1, 2 I_24)) and
`albert_num.py` (the same algebra in double precision, built from the exact structure
tensor, which it caches in `struct.npy`). Both are copied unchanged from the unified
manuscript's packet. The flat Euclidean product on the packed coordinates is not the
trace form; every Albert norm in these scripts is taken in the trace form.

`sym3/` is copied unchanged from the unified manuscript's packet: the run records, the
learning-rate pilots, the decoder certificate, the campaign summary and grid log
(`records/`), the four training and report scripts as they were run (`scripts/`; a
record, not a rerunnable pipeline: they import a campaign module and read target bases
that are not shipped, and `s1_sym3_task.py` needs torch), the campaign's two reports
(`reports/`), and its own README. `sym3_verify.py` prints the table of the sampled
design under the heading "Table 2", its number in the unified manuscript; it is the
table reproduced below.

No script prints PASS or FAIL lines; each prints the computed values, and the table
below quotes them. `run_all.py` counts PASS/FAIL lines for uniformity with the unified
packet, so both counts are zero.

## Kinds of check

*Exact* rows are rational arithmetic (the `fractions` module of Python) on random
integer or rational matrices that come from no carrier: the printed residual is an exact
rational number, and 0 means the identity holds exactly at those maps. *Regression* rows
are double-precision checks, on random real matrices or on the Albert example, and
report a relative residual or a ratio. *Record* rows are recomputed from the 552 shipped
run records of the Sym3 experiment. The Albert rows use the double-precision Albert
algebra built from an exact structure tensor obtained by Cayley-Dickson doubling over Q
(`albert_num.py`, `albert_exact.py`); in its packed coordinates the invariant trace form
is diag(1, 1, 1, 2 I_24), not the flat Euclidean product, and every Albert norm below is
taken in the trace form.

## Verification table

Numbers of results in the table below are those of round 4 of the paper. Round 5 reordered the paper (the role-complete section now comes before the single-fiber one); the round-4 to round-5 map is: Example 2.1 two-head instance -> Example 3.9; Definition 3.1 -> 4.1; Lemma 3.2 -> 4.2; Proposition 3.3 -> 4.3; Corollary 3.4 -> 4.4; Remark 3.5 -> 4.5; Remark 3.6 -> 4.6; Remark 3.8 -> 4.8; Example 3.9 -> 4.9; Proposition 3.10 -> Remark 4.10; Definition 4.1 -> 3.1; Lemma 4.2 -> 3.2; Theorem 4.3 -> 3.3; Corollary 4.4 -> 3.4; Remark 4.5 -> Remark 4.7 (self-edges); Proposition 4.7 -> 3.12; Example 4.8 -> 3.13; Corollary 4.9 -> Remark 3.14; Corollary 4.10 -> Lemma 3.15; Remark 4.11 -> 3.16; Remarks 5.4 and 5.5 -> Remark 5.4; Example 5.6 -> 5.5. New in round 5: Corollary 3.5 (positive scalars), Proposition 3.6 (normal form), Corollary 3.7 (classification), Proposition 3.8 (head width), Example 3.10 (three heads, four tokens); their checks are the rows marked N below. The letter after each
quantity names the script that prints it (key in the table above).

| result | quantity | category | value |
|---|---|---|---|
| Example 2.1 | one head, constant M: max abs(H^QK - I) over 125 triangles; single-fiber M - M^2 (G) | exact | 0; nonzero |
| Example 2.1 | two-head mixture with rational weights: max abs(H^QK_ijr - I) (G) | exact | nonzero |
| Example 2.1 | the printed instance (uniform head with I, previous-token head with J, 3 causal tokens): loop through token 1 on edge 2->3 (G); also proved in Lean, `formal/OAG/TwoHead.lean` | exact | -5I+5J; every other loop I |
| Example 2.1 | the two-head mixture with random M_2: some loop through the root is not a scalar matrix; the printed J instance's loop on 2->3 is not scalar (G) | exact | True; True |
| Proposition 3.6 (r5) | gauged edge map equals the transported loop; root edges and bridges become I; random gauge acts by one conjugation; family rebuilt from its loops (N) | exact | True; True; True; True |
| after Corollary 3.5 (r5) | T_{3<-2} = -I: H_321 (N) | exact | -I |
| Proposition 3.8 (r5) | O D_ij P, widths 1,1,2: every loop through the root is O (positive diagonal) O^-1 (N) | exact | True |
| Example 3.9 (r5) | rank-one heads: loop on 2->3; heads I, Omega: loop on 2->3 (N) | exact | diag(1,12); -5I+5Omega |
| Example 3.10 (r5) | ten edge maps invertible; transported loops; commutator determinants (N) | exact | True; as printed; -74689/396900, -308587/56700, -68/225 |
| after Proposition 3.8 (r5) | two heads with M_1 invertible: transported loops commute, 3 trials (N) | exact | True |
| after Proposition 3.8 (r6) | two rank-2 heads on Q^3, neither invertible: transported loops commute, 3 trials (N) | exact | True |
| after Proposition 3.8 (r6) | heads I and N = (0 1; 0 0), three tokens: loop on 2->3; diagonalizable (N) | exact | I+5N; False |
| Remark 3.14 (r5) | series of the projective score minus eps^4 norm(Pi_0 Z)^2/(2d); scale invariance (N) | symbolic | 0; 0 |
| Section 6 (r5) | B = I, P = I, Q = Omega: P^T B Q (N) | exact | Omega |
| Proposition 3.12 (r5) | norm(log H - eps^2 b(x_i - x_j, y_j - y_k))/eps^4 with p(x), q(y) terms, eps 0.2 -> 0.025 (N) | regression | 8.53 -> 8.67 |
| FIG. 2b (r5) | projective score of the role-complete loop: vertex gauge max; receiver-side max; curved control at strength 1 (F) | regression | 9.1e-31; 5.8e-31; 0.0705 |
| Lemma 3.2 | rho - F u_k, rectangular maps between fibers of dimensions 2-5; rank-one maps (G) | exact | 0; 0 |
| Lemma 3.2 | norm(rho - F u_k) / norm(F u_k), Gaussian 27x27 maps of rank 27 and 20 (A) | regression | <= 4.8e-16 |
| Proposition 3.3 | reciprocity and flatness of C_i C_j^-1; C_i rebuilt from path products; scalar attention after the gauge (G) | exact | 0; 0; 0 |
| Proposition 3.3 | the same on the Albert carrier, structure-group C_i: reciprocity; rebuilt C_i; scalar attention (A) | regression | 4.6e-15; 1.0e-15; 8.3e-16 |
| Remark 3.5 | loop product of an unfilled reciprocal 4-cycle; A I - I for the two-vertex family (G) | exact | nonzero; nonzero |
| Example 3.9 | three random F4 edges: dim Fix(H) (relative threshold 1e-8); norm(rho) on a unit payload in the blind subspace, with norm(H - I)_2 = 1.00 (A) | regression | 3 (gap 3.7e14); 1.2e-15 |
| Proposition 3.10 | rho^sigma - (F sigma_k - sigma_ij) on a flat and on a random family; rho^sigma + sigma_ij on the flat one; on the random one (G) | exact | 0; 0; nonzero |
| Proposition 3.10 | norm(rho^sigma + sigma_ij) / norm(sigma_ij) on a flat Albert family (A) | regression | 7.2e-16 |
| Lemma 4.2 | norm(H^QK(gauged) - g^Q_i H^QK (g^Q_i)^-1) / norm(H^QK); class functions tr (H^QK)^m, m <= 3; trace of the collapsed loop, relative change (G) | regression | 2.6e-14; 2.3e-11; 96.7 |
| Theorem 4.3 | sparse routing, 7 tokens, 116 routed triangles: family built from (1) alone; residual of (1); of (2); of (3); scalar attention (G) | exact | 0; 0; 0; 0 |
| Theorem 4.3 | family built from independent C^Q_i, C^K_j: residual of (1); of (3) (G) | exact | 0; 0 |
| Theorem 4.3 | one edge sheared: H^QK_ijr - I and the factorization residual at that edge (G) | exact | nonzero; nonzero |
| Corollary 4.4 | heads M_1 = I, M_2 = 2I: max abs(H^QK_ijr - I); every loop a scalar matrix (G) | exact | 25/26; True |
| Corollary 4.4 | family mu_ij C^Q_i (C^K_j)^-1 with signed rational mu: every triangle loop equals mu_ij mu_jk/(mu_jj mu_ik) I; edge maps rebuilt from the scalars of the loops through the root (G) | exact | True; True |
| Remark 4.5 | single-fiber loop on the same role-flat family, 45 triangles of distinct tokens (G) | exact | nonzero |
| Proposition 4.7 | norm(log H^QK - eps^2 b(.)) / eps^4 for log T_eps = eps^2 b + eps^4 c, random bilinear b, c, as eps = 0.4 -> 0.0125 (G) | regression | 38.4 -> 41.7; halving slope 4.00 |
| Corollary 4.9 | c(H) / (1/2 eps^4 norm(Z_2)^2), same family and eps (G) | regression | 0.974 -> 0.9995 |
| Corollary 4.10 | W^QK - W^base - W^role, 20 random triangles (G) | exact | 0 |
| Lemma 5.2 | F^E - G_i F^B G_k^-1; H^E - G_i H^B G_i^-1; flat stays flat (G) | exact | 0; 0; 0 |
| Lemma 5.2 | Albert layer, 4 tokens, curved B (min norm(F^B)/norm(B) = 0.123): relative residuals of the two identities; flat stays flat (A) | regression | 5.1e-15; 1.1e-15; 1.0e-15 |
| Proposition 5.3 | F - G_i B_{i<-j} (I - G_j) B_{j<-k} on a flat family; triangles with F nonzero (G) | exact | 0; 24 of 24 |
| Proposition 5.3 | FIG. 2: left-only norm(F)/norm(B_{i<-k}) at strength 1; vertex gauge, maximum over 41 strengths (F, A) | regression | 0.418; 1.1e-15 |
| Remark 5.5 | role-complete loops of the left-only family: flat B; curved B against G_i H^QK(B) G_i^-1 (G) | exact | 0; 0 |
| Proposition 6.1 | dim im(I - s12) and dim (Sym^3 V)^perp at n = 26 (C) | exact | 8450; 14300 |
| Proposition 6.1 | projector identities, largest residual (V, C); recomputed ceilings against the recorded ones (C) | regression | 6.7e-16; 6.1e-11 |
| Section 6 | runs; controlled combinations failing their control (V) | record | 552; 45 of 92 |
| Section 6 | readable linear cells, sampled design: count; largest gap; median gap; within 0.05 (V) | record | 84; 0.0748; 4.3e-5; 78 |
| Sym3 table below | the 28 entries (V) | record | as printed |
| Sym3 account below | seed spread over the 16 cells passing at every seed; pilot at learning rate 1e-2: lowest R^2, R^2 at step 1500, final (V) | record | 0.0009; -37.22, -32.27, -0.092 |
| Sym3 account below | saved readouts: largest symmetric fraction on alternating arms; split audit; decoder error (V) | record | 1.5e-40; 99.62%; 1.6e-15 |

## The Sym3 experiment in full

Section 6 of the note keeps one paragraph on this experiment and frames it as a sanity
check of the computed ceilings, not as a test of Proposition 6.1. On the sampled
Gaussian design every linear arm is ordinary least squares, and with enough data its
optimum is exactly the orthogonal projection that defines the ceiling; and an
alternating arm's readout factors through I - s12 by construction, so its pulled-back
functional cannot have a totally symmetric component whatever the training does. The
material below is the full account that the paper carried until round 2.

**The grid.** The grid trained linear arms (two-placement alternating, single-placement
alternating, two-placement symmetric, single-placement symmetric, both channels, the
full tensor, and an alternating arm padded with a fixed random linear image of itself to
the parameter count of the two-channel arm), two-hidden-layer MLP arms on each feature
type, and an MLP on the raw concatenated slots, on seven 273-dimensional targets, each a
subspace of trilinear functionals: the copies of the 273 inside Sym^3 V and inside
Lambda^3 V, the copy of the 273 inside V (x) f4 in two orthonormal bases (one subspace,
so one column of the table below), a random subspace of V(x)V(x)V, and random subspaces
of the full Sym^3 V and Lambda^3 V. The copy inside V (x) f4 is not totally symmetric or
totally alternating but is mostly alternating: two thirds of its norm lies in the sign
isotype Lambda^3 V and one third in the standard isotype, none in Sym^3 V, which is why
the alternating arm reaches 1 on it and the symmetric arm 1/3. This copy is placed with V
in slot 1 and f4 inside Lambda^2 V in slots 2 and 3, and the single-placement arms form
their degree-two feature from slots 1 and 2. The isotype fractions do not depend on
either choice, but the single-placement ceilings 3/4 (alternating) and 1/4 (symmetric)
on this target do: its standard component is antisymmetric under s23, and a quarter of
that component's norm is antisymmetric under s12.

**Designs, optimizers, seeds.** Designs were the Gaussian slot population of Section 6
(*sampled*), three learned entity-embedding designs (a 26-dimensional table, a
64-dimensional table mapped to 26, and a variant whose alternating feature runs at 39
dimensions), and frozen true carriers; optimizers were Adam and SGD; seeds 0, 1, 2 on
the decisive cells; 552 runs in all.

**The control gate.** A cell is read only if the same arm, at the same design, optimizer
and seed, reaches its own reachable control target (R^2 >= 0.9 on a target whose ceiling
is 1). 45 of the 92 controlled combinations fail that gate and are excluded. None of the
failures is a linear arm on the sampled design. They are: all 25 SGD combinations on the
learned-embedding designs (SGD does not train the embedding tables); the 5 Adam
combinations of the 64-dimensional-table design; 4 of the 5 Adam combinations of the
two-channel arm on the other learned and frozen-carrier designs; and the remaining 11
MLP combinations (every MLP arm except the three on the sampled design under Adam).
Every linear arm on the sampled design passes. `sym3/sym3_verify.py` prints the failing
combinations by design and optimizer.

**Measured held-out R^2 on the sampled design, SGD, seed 0**, with the ceiling of
Proposition 6.1 in parentheses (printed by `sym3/sym3_verify.py`; Table 1 of the note
until round 2):

| arm | 273 in Sym^3 V | 273 in Lambda^3 V | 273 in V (x) f4 | random |
|---|---|---|---|---|
| alternating, two placements | -0.019 (0) | 1.000 (1) | 1.000 (1) | 0.809 (0.814) |
| alternating, one placement | -0.011 (0) | 1.000 (1) | 0.749 (0.750) | 0.475 (0.481) |
| symmetric, one placement | 1.000 (1) | -0.012 (0) | 0.245 (0.250) | 0.513 (0.519) |
| symmetric, two placements | 1.000 (1) | -0.021 (0) | 0.324 (0.333) | 0.849 (0.852) |
| both channels | 1.000 (1) | 1.000 (1) | 1.000 (1) | 1.000 (1) |
| full tensor | 1.000 (1) | 1.000 (1) | 1.000 (1) | 1.000 (1) |
| alternating, padded | -0.027 (0) | 1.000 (1) | 1.000 (1) | 0.808 (0.814) |

**Agreement.** On the sampled design, counting each distinct target subspace once, the
84 readable linear cells across both optimizers sit within 0.075 of their ceilings, with
median gap 4.3e-5 and 78 of 84 within 0.05. The six largest gaps are Adam runs on cells
whose ceiling is exactly 0, ending at negative R^2 between -0.057 and -0.075. Over the
16 cells run at seeds 0, 1 and 2 whose controls pass at every seed, the seed spread is
at most 0.001. Random 273-dimensional subspaces of the full Sym^3 V and Lambda^3 V
behave exactly as the copies of the 273 inside them do.

**Learning-rate pilot.** The grid runs Adam at learning rate 3e-3, because Adam at 1e-2
was unstable on this problem: in an archived pilot at that rate, the two-placement
alternating arm on the totally symmetric target of the sampled design, a cell whose
ceiling is exactly 0, fell to R^2 = -37.2 at step 500 of 8000, was at -32.3 at step 1500,
and ended at -0.092. Pre-clipping gradient norms were not recorded.

**Saved readouts.** Final readout weights were saved for the two-placement, padded,
both-channel and full-tensor linear arms on every design except the 39-dimensional one,
and not for the single-placement arms, that design or the nonlinear arms. On every saved
readout the functional pulled back to slot coordinates has no totally symmetric
component on an alternating arm (largest fraction 1.5e-40) and no totally alternating
component on a symmetric arm, whichever target it was trained on. This is forced by the
architecture: an alternating arm's readout factors through I - s12.

**Learned representations.** Models that learned their own 26- or 39-dimensional entity
representation from scratch, with Adam, also land on the predicted split (reachable
controls at 1.000, the opposite channel at -0.0002). The learned-embedding designs hold
out ordered triples rather than whole S3 orbits, so 99.6% of their test triples (8161 of
8192) have a permutation in the training split; they are optimization results, not tests
of compositional generalization, and only their reachable-control ceilings of 1 are
quoted.

**Nonlinear arms.** The MLP arms say nothing about impossibility: the two alternating
placements generically determine a rank-one tensor a (x) b (x) c, and an explicit decoder
reconstructs Gaussian triples to relative error 1.6e-15. That the alternating MLP
reached its reachable control (0.966) and not the symmetric target (-0.0001) is an
architecture and optimization observation about that network.

**Not tested or not recorded.** The 273 occurs four times in V(x)V(x)V; the named targets
are three of the copies, and the fourth, which lies in (Sym^3 V)^perp, the span the two
alternating placements read, was not tested. The indices of the training triples
actually drawn, pre-clipping gradient norms and model checkpoints were not recorded.

**Other designs.** Control-passing linear cells on the other designs are not ceiling
cells: the ceilings are computed for the sampled population, and those designs are not
shown to meet the hypotheses (an S3-invariant population for the zero ceilings, the
identity covariance for the fractions). Some of them sit far from the algebraic values:
on the frozen-carrier design with Adam, the two-placement alternating arm reads -0.380
on the totally symmetric target, whose algebraic value is 0 (and the two-placement
symmetric arm -0.431 on the totally alternating one).

## Last run of `python run_all.py`

    general_bundle_checks.py     exit 0     0.7 s  PASS   0  FAIL 0
    gauge_checks.py              exit 0     0.6 s  PASS   0  FAIL 0
    sym3/sym3_verify.py          exit 0     0.2 s  PASS   0  FAIL 0
    sym3/sym3_ceilings.py        exit 0     2.8 s  PASS   0  FAIL 0
    fig_gauge.py                 exit 0     4.7 s  PASS   0  FAIL 0

Against the outputs saved before round 2, the only differences are the elapsed-time
stamps printed in the section headers of `gauge_checks_output.txt` and
`general_bundle_checks_output.txt`; every computed value is unchanged.
