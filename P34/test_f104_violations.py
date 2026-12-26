"""Point 34 Discovery Engine:
1. Reproduce F104_89 from SharpDoublingBarrier/Barriers.lean.
2. Compute exact cyclic r_3(Z/mZ) for m = 1..45 and check if ANY cyclic modular lift
   r_3(Z/mZ) * F(x) <= F(m * x) (or partial-block lift!) VIOLATES F104_89!
3. Also check ALL unequal-stride / multi-block / parity-interleaved / Behrend-like
   3-AP-free constructions to discover what NEW true combinatorial inequality of r_3(N)
   breaks F104_89 (1.168539) and pushes past 6/5 (1.20) toward 5/4 (1.25)!
"""
import itertools, math

# 1. Exact F104_89 from Barriers.lean (M = 54, P = 108, A = 208)
def g104_89(i):
    if i <= 26:
        if i <= 14:
            if i <= 9:
                return 440 * i if i <= 1 else 135 + 305 * i
            elif i <= 12: return 2160 + 80 * i
            elif i <= 13: return 432 + 224 * i
            else: return 440 * i - 2376
        elif i <= 18:
            return 648 + 224 * i if i <= 15 else 2808 + 80 * i
        elif i <= 24: return 5400 - 64 * i
        else: return 3672 + 8 * i
    elif i <= 54:
        if i <= 40:
            if i <= 30:
                return 864 + 116 * i if i <= 28 else 3888 + 8 * i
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

def F104(x, d=108):
    # Profile.F d x = A * M * x + G_interp(x mod 2d)
    # Wait: let's check PeriodicPWL! For d = 54 (so 2d = 108 = P!), F(54, x) = 208 * x + g104_89(x % 108)?
    # Check F(54, 54) = 208*54 + g(54) = 11232 + 7992 = 19224!
    # Check F(54, 108) = 208*108 + g(0) = 22464!
    # Ratio = 22464 / 19224 = 104 / 89!! EXACT!
    return 208 * x + g104_89(x % 108)

assert F104(54) == 19224 and F104(108) == 22464 and 89 * F104(108) == 104 * F104(54)
print("Verified F104_89(54) = 19224, F104_89(108) = 22464, ratio = 104/89 =", 104/89)

# Check min F104(q*x) / F104(x) for every q = 1..60!
print("\n=== Tightest cyclic/product lift ratio min_x F104(q*x)/F104(x) for q = 2..40 ===")
for q in range(2, 41):
    # Since F104 is periodic mod 108, check x in 1..1080!
    ratios = [(F104(q * x) / F104(x), x) for x in range(1, 541)]
    mn, best_x = min(ratios)
    # Compare with known cyclic r_3(Z/qZ) and interval r_3((q+1)//2)!
    # Wait: if b > mn, then `b * F(x) <= F(q * x)` VIOLATES F104_89!!
    b_needed = math.floor(mn) + 1
    if q <= 30 or b_needed / q < 0.36:
        print(f"  q={q:2d}: min F104(q*x)/F104(x) = {mn:.5f} (at x={best_x:3d}) -> violates if b >= {b_needed} (b/q = {b_needed/q:.4f})")

# Now compute EXACT cyclic r_3(Z/mZ) for m = 3..29 (backtracking, fast for odd/even m <= 29)!
# NOTE: For EVEN m, a 3-AP mod m is a + c == 2b (mod m) with a, b, c pairwise distinct!
def exact_cyclic_r3(m):
    # Precompute forbidden triples in Z/mZ
    adj = [0] * m
    triples = []
    for a in range(m):
        for b in range(m):
            if a == b: continue
            c = (2 * b - a) % m
            if c != a and c != b:
                if a < c:
                    triples.append((a, b, c))
    # Map each vertex to list of pairs it completes
    forb = [[] for _ in range(m)]
    for a, b, c in triples:
        forb[a].append((b, c))
        forb[b].append((a, c))
        forb[c].append((a, b))
    # Fix 0 in S by translation invariance!
    best = [1]
    best_set = [[0]]
    cur = [0]
    in_s = [False] * m
    in_s[0] = True
    def bt(start, rem_cand):
        if len(cur) + rem_cand <= best[0]:
            return
        if len(cur) > best[0]:
            best[0] = len(cur)
            best_set[0] = list(cur)
        for v in range(start, m):
            if len(cur) + (m - v) <= best[0]:
                break
            ok = True
            for x, y in forb[v]:
                if in_s[x] and in_s[y]:
                    ok = False; break
            if ok:
                in_s[v] = True
                cur.append(v)
                bt(v + 1, m - v - 1)
                cur.pop()
                in_s[v] = False
    bt(1, m - 1)
    return best[0], best_set[0]

print("\n=== Exact cyclic r_3(Z/mZ) vs F104_89 ===")
for m in range(3, 28):
    r, wit = exact_cyclic_r3(m)
    mn = min(F104(m * x) / F104(x) for x in range(1, 541))
    viol = r > mn + 1e-12
    print(f"  m={m:2d}: r_3(Z/{m}Z) = {r:2d} (wit={wit}), F104 min = {mn:.5f} | VIOLATES F104_89? {viol}")
