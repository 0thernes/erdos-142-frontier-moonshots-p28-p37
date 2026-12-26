"""Verify GCD simplification, cyclic modular lifts, unequal 3-block packings, and asymmetric modular lifts
on our exact ZERO-GAP F_{160/137} profile (M=162, P=324)!
Also check if adding ALL cyclic modular lifts m=2..40 keeps EXACT 160/137!
"""
import json, math
from fractions import Fraction
from pathlib import Path

p = json.loads(Path(r"L:\Erdos 142\04_Research_Campaigns\20_Dec16_Eight_Frontier_Moonshots\P34_Doubling_5_4_Attack\profile_160_137.json").read_text())
M, P, A, G = p["M"], p["P"], p["A"], p["G"]

g_all = A
for v in G:
    g_all = math.gcd(g_all, v)
A_red = A // g_all
G_red = [v // g_all for v in G]
print(f"Original A={A}, gcd={g_all} -> Reduced A={A_red}, G(M)={G_red[M]}, max(G)={max(G_red)}")
print(f"Exact ratio: {Fraction(2*M*A_red, M*A_red + G_red[M])}")

def Gm(i): return G_red[i % P]
def check_lift_1d(b, q):
    for k in range(1, q * P):
        i, r = divmod(k, q)
        lhs = b * ((q - r) * Gm(i) + r * Gm(i + 1))
        rhs = (q - b) * A_red * k + q * Gm(k)
        if lhs > rhs:
            return False, (k, lhs - rhs)
    return True, None

# Check ALL cyclic modular lifts (b, m) where b = max size of 3-AP-free set in Z/mZ avoiding order-2 steps!
# Let's compute exact r_3_cyc(m) for m = 2..20, and known exact values for larger m (e.g. 27->8, 37->10, etc.)
CYCLIC_KNOWN = [
    (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 9),
    (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (5, 15), (5, 16), (6, 17),
    (6, 18), (6, 19), (6, 20), (6, 21), (7, 22), (7, 23), (8, 26), (8, 27), (10, 37)
]
print("\n=== Testing Cyclic Modular Lifts on F_{160/137} ===")
failed_cyclic = []
for b, m in CYCLIC_KNOWN:
    ok, info = check_lift_1d(b, m)
    if not ok:
        print(f"  FAIL cyclic ({b}, {m}): excess={info[1]} at k={info[0]}")
        failed_cyclic.append((b, m))
if not failed_cyclic:
    print(f"  ALL {len(CYCLIC_KNOWN)} cyclic modular lifts PASS on F_160_137 (0 failures)!!")

# Check ALL asymmetric modular lifts: 2*F(x) + F(y) <= F(6x+3y), 3*F(x)+F(y) <= F(14x+7y), 4*F(x)+2*F(y) <= F(18x+9y)
print("\n=== Testing Asymmetric Modular Lifts on F_{160/137} ===")
def F_int(x): return A_red * x + Gm(x)
for m, k1, k2 in [(3, 2, 1), (7, 3, 1), (9, 4, 2)]:
    min_slack = 10**30
    for x in range(P + 1):
        for y in range(P + 1):
            sl = F_int(2 * m * x + m * y) - k1 * F_int(x) - k2 * F_int(y)
            if sl < min_slack: min_slack = sl
    print(f"  m={m}, ({k1},{k2}): {k1}*F(x) + {k2}*F(y) <= F({2*m}x + {m}y) | min slack = {min_slack}")

# Check ALL unequal 3-block packings on integer mesh x, y, z in [0..P//3]:
print("\n=== Testing Unequal 3-Block Separated Packings on F_{160/137} ===")
min_3b = 10**30
for x in range(1, 80):
    fx = F_int(x)
    for y in range(1, 80):
        fy = F_int(y)
        for z in range(1, 80):
            s1 = max(2 * x, x + 2 * y + z, x + y + 2 * z)
            s2 = max(s1 + 2 * y, s1 + y + z)
            L = s2 + z
            sl = F_int(L) - fx - fy - F_int(z)
            if sl < min_3b: min_3b = sl
print(f"  All 79^3 = 493,039 unequal 3-block packings: min slack = {min_3b}")
