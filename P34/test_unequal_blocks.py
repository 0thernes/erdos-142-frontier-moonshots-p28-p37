"""Test whether UNEQUAL-LENGTH k-block interval packings (k = 3, 4, 5, 6, 7, 8)
or mixed stride+interval packings VIOLATE F104_89 (104/89)!
Also print exact min r_3(2N)/r_3(N) for N = 1..105 from k3_inductive_table.csv.
"""
import csv, itertools
from pathlib import Path

# 1. Exact r_3(2N)/r_3(N) for N = 1..105
r3 = {}
with Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\erdos142-opus-computation\results\k3_inductive_table.csv").open() as f:
    for row in csv.DictReader(f):
        r3[int(row["N"])] = int(row["r"])

ratios_real = [(r3[2*N] / r3[N], N, r3[N], r3[2*N]) for N in range(1, 106)]
ratios_real.sort()
print("=== Smallest 15 actual values of r_3(2N)/r_3(N) for N = 1..105 ===")
for rat, N, rN, r2N in ratios_real[:15]:
    print(f"  N={N:3d}: r_3({2*N:3d})/r_3({N:3d}) = {r2N:2d}/{rN:2d} = {rat:.5f}")

# 2. F104_89 exact evaluator (continuous piecewise linear on R_+, period 108 at d=54)
def g104_89(i):
    if i <= 26:
        if i <= 14:
            if i <= 9: return 440 * i if i <= 1 else 135 + 305 * i
            elif i <= 12: return 2160 + 80 * i
            elif i <= 13: return 432 + 224 * i
            else: return 440 * i - 2376
        elif i <= 18: return 648 + 224 * i if i <= 15 else 2808 + 80 * i
        elif i <= 24: return 5400 - 64 * i
        else: return 3672 + 8 * i
    elif i <= 54:
        if i <= 40:
            if i <= 30: return 864 + 116 * i if i <= 28 else 3888 + 8 * i
            elif i <= 36: return 6048 - 64 * i
            elif i <= 39: return 864 + 80 * i
            else: return 224 * i - 4752
        elif i <= 45:
            if i <= 41: return 440 * i - 13392
            elif i <= 42: return 224 * i - 4536
            else: return 1512 + 80 * i
        elif i <= 53: return 305 * i - 8613
        else: return 440 * i - 15768
    else:
        return 148 * (108 - i)

def F(x): return 208 * x + g104_89(x % 108)

# 3. Check 3-block and 4-block UNEQUAL-LENGTH interval packings inside [0, L)!!
# Given intervals [p_i, p_i + len_i) (continuous real lengths, scaling by large factor so -1 vanishes -> open intervals (p_i, p_i+len_i)):
# Two blocks (p_i, len_i) and (p_j, len_j) have NO 3-AP iff:
#   - (i, i, j): 2*(p_i + len_i) <= p_i + p_j  <=> p_j >= p_i + 2*len_i  (for i < j)
#   - (i, j, j): 2*p_j >= p_i + len_i + p_j + len_j <=> p_j >= p_i + len_i + len_j
# So consecutive gap g_{ij} = p_j - (p_i + len_i) >= max(len_i, len_j)!
# And for triple (i < j < k): NO (i, j, k) 3-AP iff EITHER:
#   2*(p_j + len_j) <= p_i + p_k   (i.e. p_k >= 2*p_j + 2*len_j - p_i)
#   OR 2*p_j >= p_i + len_i + p_k + len_k  (i.e. p_k + len_k <= 2*p_j - p_i - len_i)!
# Let's search over ALL 3-block, 4-block, and 5-block packings on grid 0..108 (period 108, or up to L = 324)!
# For 4 blocks on [0, L): check if ANY valid 4-block unequal-length packing has F(l0)+F(l1)+F(l2)+F(l3) > F(L)!!
print("\n=== Testing 3-block unequal-length packings against F104_89 ===")
# For 3 blocks with lengths (a, b, c) and offsets (0, p1, p2):
#   p1 >= a + max(a, b)
#   p2 >= p1 + b + max(b, c)
#   AND (p2 >= 2*(p1 + b)  OR  p2 + c <= 2*p1 - a)
# Notice the two cases:
#   Case 1 (p2 >= 2*(p1 + b)): minimal p1 = a + max(a,b), minimal p2 = max(p1 + b + max(b,c), 2*p1 + 2*b), L = p2 + c.
#   Case 2 (p2 + c <= 2*p1 - a): minimal p2 = p1 + b + max(b,c), need p1 >= a + b + c + max(b,c) and p1 >= a + max(a,b), L = p2 + c!
best_viol3 = (0, None)
# Sample grid of step 2 (since 108 is even, and vertices of F104 are integers 0..54):
for a in range(1, 109, 2):
    for b in range(1, 109, 2):
        for c in range(1, 109, 2):
            # Case 1
            p1 = a + max(a, b)
            p2 = max(p1 + b + max(b, c), 2 * (p1 + b))
            L1 = p2 + c
            diff1 = F(a) + F(b) + F(c) - F(L1)
            if diff1 > best_viol3[0]: best_viol3 = (diff1, ('C1', a, b, c, L1))
            # Case 2
            p1_2 = max(a + max(a, b), a + b + c + max(b, c))
            p2_2 = p1_2 + b + max(b, c)
            L2 = p2_2 + c
            diff2 = F(a) + F(b) + F(c) - F(L2)
            if diff2 > best_viol3[0]: best_viol3 = (diff2, ('C2', a, b, c, L2))
print("Best 3-block violation of F104_89:", best_viol3)

# 4. NOW TEST 4-BLOCK UNEQUAL-LENGTH PACKINGS WITH PATTERN {0, 1, 3, 4} (or ALL 8 sign patterns of the 4 triples)!!
# Wait: for 4 blocks of lengths (a, b, c, d) at (0, p1, p2, p3):
#   In symmetric {0, 1, 3, 4} (like {0, 2, 6, 8} for equal lengths):
#   Triple (0, 1, 2): 2*(p1 + b) <= p2  (i.e. p2 >= 2*p1 + 2*b)
#   Triple (1, 2, 3): 2*p2 >= p1 + b + p3 + d  (i.e. p3 + d <= 2*p2 - p1 - b)
#   Triple (0, 1, 3): 2*(p1 + b) <= p3  (implied if p2 <= p3!)
#   Triple (0, 2, 3): 2*p2 >= a + p3 + d (Wait: p1 + b >= a, so 2*p2 >= p1 + b + p3 + d >= a + p3 + d! AUTOMATIC!!)
#   HOLD EVERYTHING!! CHECK THAT!!
#   Pattern (+, -, +, -):
#     p1 >= a + max(a, b)
#     p2 >= max(p1 + b + max(b, c), 2*p1 + 2*b)
#     p3 >= p2 + c + max(c, d)
#     AND p3 + d <= 2*p2 - p1 - b  <==>  p2 >= p1 + b + c + d + max(c, d)!!
#   SO MINIMAL L = p3 + d = p2 + c + d + max(c, d) where:
#     p1 = a + max(a, b)
#     p2 = max(2*p1 + 2*b, p1 + b + c + d + max(c, d))
#   TEST THIS FOR EQUAL LENGTHS a=b=c=d=x:
#     p1 = 2x, p2 = max(6x, 6x) = 6x, p3 = 8x, L = 9x  ==>  4 F(x) <= F(9x)!!
#   NOW TEST THIS FOR **UNEQUAL** LENGTHS (a, b, c, d) AGAINST F104_89 RIGHT NOW!!
print("\n=== Testing 4-block UNEQUAL-LENGTH {0,1,3,4}-pattern packings against F104_89 ===")
best_viol4 = (0, None)
# Also test on ALL integer grid 1..54 (step 3 -> 18^4 = 104,976 fast!) + refine around any peak!
grid = list(range(1, 55, 2)) # 27^4 = 531k
for a in grid:
    for b in grid:
        p1 = a + max(a, b)
        p2_a = 2 * p1 + 2 * b
        FaFb = F(a) + F(b)
        for c in grid:
            for d in grid:
                p2 = max(p2_a, p1 + b + c + d + max(c, d))
                L = p2 + c + d + max(c, d)
                diff = FaFb + F(c) + F(d) - F(L)
                if diff > best_viol4[0]:
                    best_viol4 = (diff, (a, b, c, d, p1, p2, L))
print("Best 4-block (+,-,+, -) violation of F104_89:", best_viol4)
