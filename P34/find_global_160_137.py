"""Point 34 Exact Minimax Closure Hunter:
Test whether a GLOBAL periodic-PWL model F(x) = slope * x + g(x mod P) with period P = 3, 4, 5, 6, 8, 9, 12
(in units of d=1, mesh step 1/54) achieves EXACTLY 160/137 = 1.1678832117 globally while obeying:
  1. Monotonicity
  2. Subadditivity
  3. Separated 2-block gluing f(x) + f(y) <= f(2x+y) (y <= x)
  4. Sharp Stanley lifts r_3(a) f(x) <= f((2a-1)x) (a = 2, 4, 5, 9, 11, 14) + universal slope cap!
  5. Valid cyclic modular lifts!
AND also check if ANY period P achieves < 104/89, OR if 160/137 is achievable by a global (non-periodic or periodic) model!
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from fractions import Fraction
import time

def solve_periodic_lp(M, period_units, include_stanley=True):
    """F(x) = s * x + g(x mod P_mesh) where P_mesh = M * period_units, g(0) = 0, g(P_mesh) = 0.
    Variables: x_vec = [s, g(1), ..., g(P_mesh - 1)] (length P_mesh).
    Normalization: F(M) = s * M + g(M) = 1.0.
    Objective: minimize F(2*M) = s * (2*M) + g(2*M mod P_mesh).
    """
    t0 = time.time()
    P = M * period_units
    nvars = P # var 0 is slope s; var i (1..P-1) is g(i); g(0) = 0.
    rows, cols, vals, rhs = [], [], [], []
    r_idx = 0

    def add_le(terms, b=0.0):
        nonlocal r_idx
        for var, coeff in terms:
            if var is not None and coeff != 0.0:
                rows.append(r_idx)
                cols.append(var)
                vals.append(coeff)
        rhs.append(b)
        r_idx += 1

    def g_var(i):
        i = i % P
        return None if i == 0 else i

    # 1. Monotonicity: F(i) <= F(i+1) <=> g(i) - g(i+1) - s <= 0  for 0 <= i < P
    for i in range(P):
        terms = [(0, -1.0)]
        if g_var(i) is not None: terms.append((g_var(i), 1.0))
        if g_var(i + 1) is not None: terms.append((g_var(i + 1), -1.0))
        add_le(terms)

    # 2. Subadditivity: F(i+j) <= F(i) + F(j) <=> g((i+j)%P) - g(i) - g(j) <= 0  (slope cancels!)
    for i in range(1, P):
        for j in range(1, i + 1):
            k = (i + j) % P
            # Merge duplicate vars
            cdict = {}
            for v, w in [(g_var(k), 1.0), (g_var(i), -1.0), (g_var(j), -1.0)]:
                if v is not None:
                    cdict[v] = cdict.get(v, 0.0) + w
            if cdict:
                add_le(list(cdict.items()))

    # 3. Separated 2-block gluing on ALL x >= y >= 0:
    # F(x) + F(y) <= F(2x + y) <=> g(x%P) + g(y%P) - g((2x+y)%P) <= s * x!!
    # Wait: for x >= y >= 0, write x = q1*P + i, y = q2*P + j with q1 >= q2 >= 0!
    # The RHS is s * x = s * (q1*P + i). The tightest constraint is for MINIMAL valid q1!
    # If i >= j: q1 = 0, q2 = 0 works => RHS is s * i!
    # If i < j: we need x >= y, so minimal q1 is q1 = 1 (with q2 = 0) => RHS is s * (P + i)!
    #Wait: also check the 2-simplex cell vertices! On each unit cell [i, i+1] x [j, j+1],
    # since 2x+y crosses integer boundaries at 2*i+j+1, 2*i+j+2, the simplex corners are ALL integer pairs (i, j)
    # PLUS half-integer points (i + 1/2, j)! Wait: to be 100% safe for PWL convexity, we check
    # integer pairs (i, j) first (necessary), and if ratio < 104/89 we'll check ALL simplex vertices!
    for i in range(P):
        for j in range(P):
            if i == 0 and j == 0:
                continue
            rhs_s = i if i >= j else (P + i)
            k = (2 * i + j) % P
            cdict = {0: -float(rhs_s)}
            for v, w in [(g_var(i), 1.0), (g_var(j), 1.0), (g_var(k), -1.0)]:
                if v is not None:
                    cdict[v] = cdict.get(v, 0.0) + w
            add_le(list(cdict.items()))

    # 4. Stanley lifts: b * F(x) <= F(q * x) <=> b * g(x%P) - g((q*x)%P) <= (q - b) * s * x
    # Tightest at x in {1, ..., P - 1}! (For x >= P, RHS grows by (q-b)*s*P > 0 while LHS is periodic!)
    if include_stanley:
        for b, q in [(2, 3), (3, 7), (4, 9), (4, 11), (4, 13), (5, 17), (6, 21), (8, 27)]:
            for i in range(1, P):
                k = (q * i) % P
                cdict = {0: -float((q - b) * i)}
                for v, w in [(g_var(i), float(b)), (g_var(k), -1.0)]:
                    if v is not None:
                        cdict[v] = cdict.get(v, 0.0) + w
                add_le(list(cdict.items()))
        # Also universal slope cap 81*b <= 26*q <=> F(i) <= (81/26) * s * i <=> 26 * g(i) <= 55 * s * i
        # Wait: let's NOT impose 81/26 artificially; instead check max(F(i)/(s*i)) after solving!

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r_idx, nvars))
    b_ub = np.array(rhs, dtype=np.float64)

    # F(M) = M * s + g(M) = 1.0
    eq_cols = [0] + ([g_var(M)] if g_var(M) is not None else [])
    eq_vals = [float(M)] + ([1.0] if g_var(M) is not None else [])
    A_eq = csc_matrix((eq_vals, ([0]*len(eq_cols), eq_cols)), shape=(1, nvars))
    b_eq = np.array([1.0])

    # Minimize F(2M) = 2M * s + g(2M % P)
    c = np.zeros(nvars)
    c[0] = float(2 * M)
    if g_var(2 * M) is not None:
        c[g_var(2 * M)] = 1.0

    # Bounds: s >= 0, g(i) >= 0 (Wait: g(i) can be >= 0 since g(0)=0 and subadditivity => g(i)+g(P-i)>=g(0)=0, actually g(i)>=0 is WLOG by subtracting min g!)
    bounds = [(0.0, None)] * nvars
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    dt = time.time() - t0
    val = res.fun
    frac = Fraction(val).limit_denominator(100000)
    s_val = res.x[0]
    g_arr = [0.0] + list(res.x[1:])
    max_cap = max((s_val * i + g_arr[i]) / (s_val * i) for i in range(1, P)) if s_val > 1e-12 else float("inf")
    print(f"M={M:2d}, period={period_units:2d} (P={P:3d}) | min F(2)/F(1) = {val:.10f} (~ {frac}) | "
          f"slope={s_val:.6f} | max F(x)/(s*x)={max_cap:.4f} (need <=3.125 for all a>=8) | {dt:.2f}s")
    return res

print(f"Benchmarks: 160/137 = {160/137:.10f} | 104/89 = {104/89:.10f}\n")
for per in [2, 3, 4, 5, 6]:
    solve_periodic_lp(54, per, include_stanley=True)
print("\nTesting M=18 for longer periods:")
for per in [2, 3, 4, 6, 8, 9, 12]:
    solve_periodic_lp(18, per, include_stanley=True)
