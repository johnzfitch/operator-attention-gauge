# The Sym³ experiment of sec:sym3

Contents:

- `records/runs/`: the 552 run records of the grid, one JSON per run (arm, target,
  design, optimizer, seed, final held-out R², per-component R², and the learned
  functional's isotype fractions).
- `records/s0_theory.json`: the closed-form ceilings of prop:linaccess for every
  target, and the projector identities.
- `records/s0b_decoder_certificate.json`, `records/s2_summary.json`,
  `records/s1_grid.log`: the decoder certificate, the aggregate summary and the
  grid log.
- `records/pilot_lr_sweeps/`: the learning-rate pilot runs.
- `scripts/`: the scripts that produced the records (`s0_sym3_theory.py`,
  `s0b_sym3_decoder.py`, `s1_sym3_task.py`, `s2_sym3_report.py`). They import the
  campaign module `cf_core` and read the 273-dimensional target bases computed by
  the a10 representation-theory step; neither is shipped, so the training and
  report scripts are included as the record of what was run, not as a rerunnable
  pipeline. `s1_sym3_task.py` needs torch. The ceilings, however, do not depend on
  the unshipped bases: `sym3_ceilings.py` (below) regenerates every one of them.
- `reports/`: the two generated reports of the campaign.
- `sym3_verify.py`: recomputes every number that sec:sym3 states — the control
  gate counts, the agreement on the sampled design, Table 2, the composition of
  the V⊗f₄ target and the projector identities — from `records/` alone, with
  numpy and the standard library. It also prints the six largest gaps, the seed
  spread, the learned-representation and MLP results, the saved-readout
  fractions, the split audit, the decoder certificate, two control-passing cells
  off the sampled design, and the learning-rate pilot. Run it from this
  directory: `python sym3_verify.py` (saved output: `sym3_verify_output.txt`).
- `sym3_ceilings.py`: regenerates every ceiling of prop:linaccess from scratch,
  with numpy and `../albert_num.py`: the S3 isotype dimensions of V(x)V(x)V, the
  projector identities, the 273 inside V(x)f4 built from the F4 Casimir of
  V(x)f4 (dimension 1352 = 26 + 273 + 1053), and the random targets from seed 0.
  Every ceiling matches `records/s0_theory.json` to 6.1e-11. Run it from this
  directory: `python sym3_ceilings.py` (saved output: `sym3_ceilings_output.txt`).
  Both scripts are run by `../run_all.py`.
