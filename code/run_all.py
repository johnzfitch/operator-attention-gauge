"""run_all.py --- regenerate every saved output of the code packet of
"When is operator-valued attention more than scalar attention?".

Runs each script below with the current Python, from its own directory, and writes
its standard output and standard error to <script>_output.txt beside it.
fig_gauge.py also rewrites ../figs/fig_gauge.pdf (it needs LuaLaTeX and the
etch-and-sketch kit).  Prints one line per script with its exit status, wall time
and the number of PASS and FAIL lines it printed (the scripts print values, not
PASS/FAIL verdicts, so both counts are normally zero).
Run from this directory:  python run_all.py
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = [
    # carrier-free checks: exact rational arithmetic and double precision
    "general_bundle_checks.py",
    # round 5: normal form, positive scalars, head width, multi-head instances (exact)
    "normal_form_checks.py",
    # the Albert-carrier rows (copied from the unified manuscript's block_rows.py)
    "gauge_checks.py",
    # the Sym^3 experiment, from its shipped run records, and its ceilings from scratch
    "sym3/sym3_verify.py", "sym3/sym3_ceilings.py",
    # FIG. 2
    "fig_gauge.py",
]

status = 0
for name in SCRIPTS:
    t0 = time.time()
    with open(os.path.join(HERE, name[:-3] + "_output.txt"), "w", encoding="utf-8") as out:
        rc = subprocess.call([sys.executable, os.path.basename(name)],
                             cwd=os.path.join(HERE, os.path.dirname(name)), stdout=out,
                             stderr=subprocess.STDOUT)
    text = open(os.path.join(HERE, name[:-3] + "_output.txt"), encoding="utf-8").read()
    n_pass = sum(line.startswith("PASS") for line in text.splitlines())
    n_fail = sum(line.startswith("FAIL") for line in text.splitlines())
    print("%-28s exit %d  %6.1f s  PASS %3d  FAIL %d" % (name, rc, time.time() - t0, n_pass, n_fail),
          flush=True)
    status |= rc != 0 or n_fail > 0
sys.exit(status)
