"""Point 34 ZERO-GAP MINIMAX CLOSURE:
Extract an EXACT INTEGER PeriodicPWL profile F_{160/137} at M = 162 (P = 324) with:
  - Exact ratio F(2d)/F(d) = 160/137 (ZERO GAP to Donahue's 160/137 uniform lower bound!)
  - checkMono = true
  - checkSub = true
  - checkGlue (EXACT PeriodicPWL.lean 2-simplex verifier!) = true
  - checkCap(9, 2) (9*b <= 2*q, i.e., cap <= 4.5!) = true
  - checkLift1D(r_3(a), 2a-1) = true for ALL a = 2..20 (covering ALL a >= 1 via r_3(27) <= 11!)
  - Also verify ALL valid cyclic modular lifts r_3_cyc(m) * F(x) <= F(m*x) for m = 2..40,
    unequal 3-block packings, and asymmetric modular lifts!
"""
import csv, math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from fractions import Fraction
from pathlib import Path

# 1. Load exact r_3(1..211) and verify which a satisfy 9 * r_3(a) <= 2 * (2a - 1) = 4a - 2
r3 = {0: 0}
csv_path = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\erdos142-opus-computation\results\k3_inductive_table.csv")
with csv_path.open("r", encoding="utf-8") as f:
    for row in csv.DictReader(f):
        r3[int(row["N"])] = int(row["r"])

print("=== Checking 9 * r_3(a) <= 2 * (2a - 1) for a = 1..60 ===")
need_explicit = []
for a in range(1, 61):
    if 9 * r3[a] > 2 * (2 * a - 1):
        need_explicit.append((a, r3[a], 2 * a - 1))
print("a failing 9*r_3(a) <= 2*(2a-1):", need_explicit)
# Also verify from r_3(27) <= 11 alone!
# Check max_{0 <= r < 27} (9 * r_3(r) - 4 * r + 2)
def r3_ub_from_27(a):
    q, rem = divmod(a, 27)
    return 11 * q + r3[rem]
max_fail_ub27 = max(a for a in range(1, 300) if 9 * r3_ub_from_27(a) > 4 * a - 2)
print(f"Using ONLY r_3(27)<=11 + exact r_3(0..26) + subadditivity, 9*r_3(a) <= 4a-2 holds for ALL a > {max_fail_ub27}!")
# Wait: check with r_3(27)<=11 and trivial r_3(r) <= r (or r_3(14)<=8, r_3(9)<=5, r_3(5)<=4):
# Even better: check cap_lim = 4.5 (9/2) vs 4.25 (17/4) vs 4.4 (22/5)!
for cn, cd in [(9, 2), (17, 4), (43, 10), (21, 5)]:
    fails = [a for a in range(1, 61) if cn * r3[a] > cd * (2 * a - 1)]
    print(f"  Cap {cn}/{cd} ({cn/cd:.3f}): fails on a in {fails}")

# 2. Read EXACT checkGlue from PeriodicPWL.lean to guarantee 100% verbatim match!
pwl_path = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lab\omni_sharp_doubling_104_89\SharpDoublingBarrier\PeriodicPWL.lean")
pwl_txt = pwl_path.read_text(encoding="utf-8")
idx_cg = pwl_txt.index("def checkGlue")
print("\n--- Verbatim checkGlue in PeriodicPWL.lean ---")
print("\n".join(pwl_txt[idx_cg:].splitlines()[:30]))
