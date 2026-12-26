"""Point 34 Exact Minimax LP Solver:
Minimize f(2) subject to f(1) = 1, f(0) = 0, and ALL true functional inequalities of r_3(N)
on a rational mesh {0, 1/M, 2/M, ..., H}:
  1. Monotonicity: f(i) <= f(i+1)
  2. Subadditivity: f(i+j) <= f(i) + f(j)
  3. 2-block separated gluing: f(i) + f(j) <= f(2i + j)  (for j <= i)
  4. 3-block separated gluing: f(i) + f(j) + f(k) <= f(s_2 + k) (valid gap)
  5. Sharp Stanley lifts: r_3(a) * f(i) <= f((2a - 1) * i)
  6. Cyclic modular lifts: r_3(Z/mZ) * f(i) <= f(m * i) (no order-2 steps)
  7. Asymmetric modular lifts: |S1| * f(i) + |S2| * f(j) <= f(2m*i + m*j)

If min f(2) > 160/137 = 1.1678832117, we BEAT THE WORLD RECORD uniform doubling bound for r_3!
And we compare against the global barrier 104/89 = 1.1685393258!
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction
import time

# Exact r_3(a) for Stanley lifts (b, q) = (r_3(a), 2a-1)
STANLEY = [
    (2, 3),   # a=2: r_3(2)=2 -> 2 f(x) <= f(3x)
    (3, 7),   # a=4: r_3(4)=3 -> 3 f(x) <= f(7x)
    (4, 9),   # a=5: r_3(5)=4 -> 4 f(x) <= f(9x)
    (5, 17),  # a=9: r_3(9)=5 -> 5 f(x) <= f(17x)
    (6, 21),  # a=11: r_3(11)=6 -> 6 f(x) <= f(21x)
    (8, 27),  # a=14: r_3(14)=8 -> 8 f(x) <= f(27x)
]

# Valid cyclic modular lifts (b, m) where b = r_3_no_order2(Z/mZ)
CYCLIC = [
    (2, 3),
    (3, 7),
    (4, 9),
    (4, 10),
    (4, 11),
    (5, 15),
    (6, 19),
    (8, 27),
]

def solve_lp(M, H, include_stanley=True, include_cyclic=True, include_asym=True, include_3block=False):
    """Variables: f[1..N] where N = M * H (f[0] = 0). Index k in 0..N-1 corresponds to f[k+1]."""
    t0 = time.time()
    N = M * H
    # Constraints in form A_ub @ x <= b_ub
    rows = []
    cols = []
    vals = []
    rhs = []
    r_idx = 0

    def add_le(terms, b=0.0):
        nonlocal r_idx
        for var, coeff in terms:
            if var > 0: # f[0] = 0
                rows.append(r_idx)
                cols.append(var - 1)
                vals.append(coeff)
        rhs.append(b)
        r_idx += 1

    # 1. Monotonicity: f(i) - f(i+1) <= 0
    for i in range(1, N):
        add_le([(i, 1.0), (i + 1, -1.0)])

    # 2. Subadditivity: f(i+j) - f(i) - f(j) <= 0  (1 <= j <= i, i+j <= N)
    for i in range(1, N):
        for j in range(1, min(i, N - i) + 1):
            if i == j:
                add_le([(2 * i, 1.0), (i, -2.0)])
            else:
                add_le([(i + j, 1.0), (i, -1.0), (j, -1.0)])

    # 3. 2-block gluing: f(i) + f(j) - f(2i + j) <= 0  (1 <= j <= i, 2i+j <= N)
    for i in range(1, N // 2 + 1):
        for j in range(1, min(i, N - 2 * i) + 1):
            if i == j:
                add_le([(i, 2.0), (3 * i, -1.0)])
            else:
                add_le([(i, 1.0), (j, 1.0), (2 * i + j, -1.0)])

    # 4. Stanley lifts: b * f(i) - f(q * i) <= 0
    if include_stanley:
        for b, q in STANLEY:
            for i in range(1, N // q + 1):
                add_le([(i, float(b)), (q * i, -1.0)])

    # 5. Cyclic lifts: b * f(i) - f(m * i) <= 0
    if include_cyclic:
        for b, m in CYCLIC:
            for i in range(1, N // m + 1):
                add_le([(i, float(b)), (m * i, -1.0)])

    # 6. Asymmetric modular lifts: k1*f(i) + k2*f(j) - f(2*m*i + m*j) <= 0
    if include_asym:
        for m, k1, k2 in [(3, 2, 1), (7, 3, 1), (9, 4, 2)]:
            for i in range(1, N // (2 * m) + 1):
                for j in range(1, (N - 2 * m * i) // m + 1):
                    if i == j:
                        add_le([(i, float(k1 + k2)), (3 * m * i, -1.0)])
                    else:
                        add_le([(i, float(k1)), (j, float(k2)), (2 * m * i + m * j, -1.0)])

    # 7. 3-block separated gluing (non-redundant!):
    # Blocks I0=[0, x), I1=[s1, s1+y), I2=[s2, s2+z):
    # Valid if s1 >= max(2x, x+y), s2 >= max(2*(s1+y), s1+y+z) -- wait, also 2*(s1+y) kills (0,1,2) AND (1,1,2)!
    # What if (0, 1, 2) is killed by s2 + z <= 2*s1 - x? Impossible since s2 >= s1 + y.
    # So s2 >= max(2*(s1+y), s1+y+z) AND s2 >= s1 + 2*y (implied by 2(s1+y)),
    # AND no (0, 2, 2): 2*s2 - (s2+z) >= x <=> s2 >= x + z (implied by s1+y+z).
    # Wait: what about 3-block gluing in [0, 2x+y+...]? Notice if s1 = max(2x, x+y),
    # then s1+y is the length of the 2-block gluing of (x, y), and adding z at max(2(s1+y), s1+y+z)
    # is ALREADY implied by applying 2-block gluing TWICE: f(x)+f(y) <= f(s1+y), then f(s1+y)+f(z) <= f(max(2(s1+y), s1+y+z))!
    # Wait: IS there a 3-block packing NOT implied by two 2-block gluings?!
    # YES! When I0=[0, x), I1=[s1, s1+y), I2=[s2, s2+z) with (0, 1, 2) killed from the OTHER side:
    # We need 2*I1 disjoint from I0+I2!
    #   I0 + I2 = [s2, s2 + x + z), 2*I1 = [2*s1, 2*s1 + 2*y).
    #   Disjointness needs EITHER s2 >= 2*s1 + 2*y  OR  s2 + x + z <= 2*s1!!
    #   WAIT A SECOND!! CHECK THE SECOND CASE: s2 + x + z <= 2*s1!!
    #   Wait: s2 >= s1 + y, so s1 + y + x + z <= 2*s1 <=> s1 >= x + y + z!!
    #   CHECK ALL CROSS-AP CONDITIONS FOR s1 >= max(2x, x+y+z), s2 >= max(s1+2y, s1+y+z) WITH s2 + x + z <= 2*s1:
    #     - (0, 0, 1): 2x <= s1.
    #     - (0, 1, 1): x <= 2*s1 - (s1+y) = s1 - y <=> s1 >= x + y.
    #     - (0, 0, 2): 2x <= s2 (implied).
    #     - (0, 2, 2): x <= s2 - z <=> s2 >= x + z.
    #     - (1, 1, 2): 2(s1+y) - s1 = s1 + 2y <= s2!
    #     - (1, 2, 2): s1+y <= s2 - z <=> s2 >= s1 + y + z!
    #     - (0, 1, 2): I0+I2 = [s2, s2+x+z) vs 2*I1 = [2*s1, 2*s1+2y):
    #       WE NEED s2 + x + z <= 2*s1!
    #       Wait: s2 >= s1 + 2y AND s2 >= s1 + y + z, so we need:
    #       s1 >= max(2x, x + 2y + z, x + y + 2z)!!
    #       THEN s2 = max(s1 + 2y, s1 + y + z), total length L = s2 + z = s1 + max(2y + z, y + 2z)!!
    #   STOP EVERYTHING!! CHECK x = y = z = 1:
    #     s1 = 4, s2 = 6, L = 7!!
    #     I0 = [0, 1), I1 = [4, 5), I2 = [6, 7)!
    #     I0 + I2 = [6, 8) -> wait: 6 + 0 = 6 < 8 = 2*4! NO (0, 1, 2) AP!!
    #     THAT IS LITERALLY {0, 4, 6} = {0, 1, 3} REFLECTED (L = 7 -> 3 f(1) <= f(7))!!
    #     AND FOR UNEQUAL (x, y, z):
    #     f(x) + f(y) + f(z) <= f(max(2x, x+2y+z, x+y+2z) + max(2y+z, y+2z))!!
    #     AND BY REFLECTION (swapping x <-> z):
    #     Check x=2, y=1, z=1: s1 = max(4, 5, 5) = 5, s2 = 7, L = 8!
    #     CHECK: I0=[0, 2), I1=[5, 6), I2=[7, 8)!
    #     Total length = 8!!  f(2) + f(1) + f(1) <= f(8)!!
    #     WAIT A SECOND!! TEST f(2) + 2 f(1) <= f(8)!!
    #     CHECK IF [0, 2) U [5, 6) U [7, 8) IS 3-AP-FREE!!
    #     Elements: {0, 1, 5, 7}! 3-APs? 0+5=5(odd), 0+7=7(odd), 1+5=6->3(no), 1+7=8->4(no), 5+7=12->6(no)!!
    #     IT IS 3-AP-FREE!! f(2) + 2*f(1) <= f(8)!! (Compare: 2-glue gives f(2)+f(1)<=f(5), then f(5)+f(1)<=f(11)!)
    #     8 vs 11!! THAT'S HUGE!!
    if include_3block:
        for x in range(1, N // 4 + 1):
            for y in range(1, N // 4 + 1):
                for z in range(1, N // 4 + 1):
                    s1 = max(2 * x, x + 2 * y + z, x + y + 2 * z)
                    s2 = max(s1 + 2 * y, s1 + y + z)
                    L = s2 + z
                    if L <= N:
                        # Group equal indices
                        counts = {}
                        for v in (x, y, z):
                            counts[v] = counts.get(v, 0.0) + 1.0
                        terms = list(counts.items()) + [(L, -1.0)]
                        add_le(terms)

    from scipy.sparse import csc_matrix
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r_idx, N))
    b_ub = np.array(rhs, dtype=np.float64)

    # Equality: f(M) = 1.0 (i.e. f(1) = 1.0)
    A_eq = csc_matrix(([1.0], ([0], [M - 1])), shape=(1, N))
    b_eq = np.array([1.0])

    # Objective: minimize f(2*M) = f(2)
    c = np.zeros(N)
    c[2 * M - 1] = 1.0

    bounds = [(0.0, None)] * N
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    dt = time.time() - t0
    val = res.fun
    frac = Fraction(val).limit_denominator(10000)
    print(f"M={M:3d}, H={H:2d}, N={N:4d} (S={int(include_stanley)},C={int(include_cyclic)},A={int(include_asym)},3B={int(include_3block)}) | "
          f"rows={r_idx:6d} | min f(2)/f(1) = {val:.10f} (~ {frac} = {float(frac):.10f}) | {dt:.2f}s")
    return res

print(f"Benchmarks: 160/137 = {160/137:.10f} | 104/89 = {104/89:.10f} | 6/5 = {6/5:.10f}\n")
solve_lp(54, 2, False, False, False, False)
solve_lp(54, 4, True, True, False, False)
solve_lp(54, 6, True, True, True, False)
solve_lp(27, 8, True, True, True, True)
solve_lp(36, 6, True, True, True, True)
solve_lp(54, 4, True, True, True, True)
solve_lp(108, 3, True, True, False, False)
