"""Point 34 ZERO-GAP MINIMAX CLOSURE TEST:
Check whether a PeriodicPWL profile (M=54, P=108) with ALL exact 2-simplex gluing vertices
(verbatim checkGlue from PeriodicPWL.lean!) achieves EXACTLY 160/137 = 1.1678832117!!
And find the MINIMUM universal slope cap C_cap = max F(x)/(s*x) at ratio 160/137!
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from fractions import Fraction

# First let's read the EXACT checkGlue definition from PeriodicPWL.lean to be 1000% faithful!
pwl_path = r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lab\omni_sharp_doubling_104_89\SharpDoublingBarrier\PeriodicPWL.lean"
pwl_txt = open(pwl_path, "r", encoding="utf-8").read()
for line in pwl_txt.splitlines():
    if "def checkGlue" in line or "def checkSub" in line or "def checkMono" in line or "def checkCap" in line or "def checkLift1D" in line:
        print("PeriodicPWL:", line)

def solve_exact_pwl(M=54, cap_limit=None, check_half_simplex=True, stanley_list=None):
    P = 2 * M
    nvars = P # var 0 = slope s (= A*M in PeriodicPWL), var i = g(i) for 1..P-1, g(0)=0
    rows, cols, vals, rhs = [], [], [], []
    r_idx = 0

    def add_le(cdict, b=0.0):
        nonlocal r_idx
        for v, w in cdict.items():
            if v is not None and w != 0.0:
                rows.append(r_idx); cols.append(v); vals.append(w)
        rhs.append(b)
        r_idx += 1

    def gv(i):
        i = i % P
        return None if i == 0 else i

    # 1. checkMono: g(i) - g(i+1) <= s  (0 <= i < P)
    for i in range(P):
        d = {0: -1.0}
        if gv(i) is not None: d[gv(i)] = d.get(gv(i), 0.0) + 1.0
        if gv(i + 1) is not None: d[gv(i + 1)] = d.get(gv(i + 1), 0.0) - 1.0
        add_le(d)

    # 2. checkSub: g((i+j)%P) - g(i) - g(j) <= 0  (1 <= j <= i < P)
    for i in range(1, P):
        for j in range(1, i + 1):
            d = {}
            for v, w in [(gv(i + j), 1.0), (gv(i), -1.0), (gv(j), -1.0)]:
                if v is not None: d[v] = d.get(v, 0.0) + w
            if d: add_le(d)

    # 3. EXACT 2-simplex checkGlue on ALL vertices of [i, i+1] x [j, j+1]:
    # Integer vertices (i, j) AND half-integer vertices (i + 1/2, j) where 2*(i+1/2) + j = 2i + j + 1 is integer!
    # At x = i + 1/2, g(x) = (g(i) + g(i+1)) / 2, and x >= y <=> (i + 1/2 >= j <=> i >= j)!
    # If i >= j: rhs_s = i + 0.5; if i < j: minimal x >= y is x = P + i + 0.5 => rhs_s = P + i + 0.5!
    for i in range(P):
        for j in range(P):
            if i == 0 and j == 0:
                continue
            rhs_s = i if i >= j else (P + i)
            d = {0: -float(rhs_s)}
            for v, w in [(gv(i), 1.0), (gv(j), 1.0), (gv(2 * i + j), -1.0)]:
                if v is not None: d[v] = d.get(v, 0.0) + w
            add_le(d)

            if check_half_simplex:
                # Half-integer vertex x = i + 0.5, y = j:
                # x >= y iff i + 0.5 >= j iff i >= j!
                rhs_s_h = (i + 0.5) if i >= j else (P + i + 0.5)
                d = {0: -float(rhs_s_h)}
                for v, w in [(gv(i), 0.5), (gv(i + 1), 0.5), (gv(j), 1.0), (gv(2 * i + 1 + j), -1.0)]:
                    if v is not None: d[v] = d.get(v, 0.0) + w
                add_le(d)

    # 4. Universal slope cap: F(i) <= cap_limit * s * i <=> g(i) <= (cap_limit - 1) * s * i
    if cap_limit is not None:
        for i in range(1, P):
            add_le({0: -float((cap_limit - 1.0) * i), gv(i): 1.0})

    # 5. Exact 1D Stanley lifts b * F(x) <= F(q * x) at ALL breakpoints x = k / q (0 < k < q * P):
    if stanley_list:
        for b, q in stanley_list:
            # Breakpoints where x or q*x hits an integer:
            # x = k / q (k = 1..q*P-1): write k = q * i + r (0 <= r < q), x = i + r/q, q*x = k!
            # F(x) = s*(k/q) + ((q-r)*g(i) + r*g(i+1))/q
            # F(q*x) = s*k + g(k % P)
            # b*F(x) <= F(q*x) <=> b*((q-r)*g(i) + r*g(i+1))/q - g(k%P) <= (q - b) * s * (k / q)
            for k in range(1, q * P):
                i, r = divmod(k, q)
                d = {0: -float((q - b) * k) / q}
                for v, w in [(gv(i), float(b * (q - r)) / q), (gv(i + 1), float(b * r) / q), (gv(k), -1.0)]:
                    if v is not None: d[v] = d.get(v, 0.0) + w
                add_le(d)

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r_idx, nvars))
    b_ub = np.array(rhs, dtype=np.float64)
    A_eq = csc_matrix(([float(M), 1.0], ([0, 0], [0, M])), shape=(1, nvars))
    b_eq = np.array([1.0])
    c = np.zeros(nvars)
    c[0] = float(2 * M) # F(2M) = 2M*s + g(0) = 2M*s!
    bounds = [(0.0, None)] * nvars
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        print(f"cap={cap_limit}: INFEASIBLE")
        return None
    s_val = res.x[0]
    g_arr = [0.0] + list(res.x[1:])
    max_cap = max((s_val * i + g_arr[i]) / (s_val * i) for i in range(1, P))
    frac = Fraction(res.fun).limit_denominator(100000)
    print(f"M={M}, cap_lim={str(cap_limit):6s}, half={int(check_half_simplex)}, stanley={len(stanley_list or [])} | "
          f"min F(2)/F(1) = {res.fun:.10f} (~ {frac}) | achieved cap = {max_cap:.6f}")
    return res

STAN = [(2,3),(2,5),(3,7),(4,9),(4,11),(4,13),(4,15),(5,17),(5,19),(6,21),(6,23),(7,25),(8,27)]
print("\n=== Sweep cap_limit with FULL half-simplex checkGlue & ALL exact 1D Stanley lifts a=2..14 ===")
for cap in [None, 6.0, 5.0, 4.5, 4.0, 3.8, 3.6, 3.5, 3.4, 3.3, 3.25, 3.2, 81/26]:
    solve_exact_pwl(54, cap_limit=cap, check_half_simplex=True, stanley_list=STAN)
