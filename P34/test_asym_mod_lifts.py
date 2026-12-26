"""Point 34 Breakthrough Hunter:
1. Test Asymmetric Modular Residue-Pair Lifts (S1 on [0, p*x), S2 on [2*p*x, 2*p*x + p*y)):
   Valid for ALL x, y >= 0 (NO y <= x restriction!) whenever:
   - S1 is 3-AP-free in Z/pZ (or Z/mZ with no order-2 steps)
   - S2 is 3-AP-free in Z/pZ (or Z/mZ with no order-2 steps)
   - S1 ∩ S2 = ∅
   - (2*S2 - S2) ∩ S1 = ∅  (kills all (S1, S2, S2) progressions!)
   - (S2 + S2) / 2 ∩ S1 = ∅ (kills all (S2, S1, S2), automatic since min(block S2) >= 2px > max(block S1)!)
   Wait: for ANY (a, b, c) with a < b < c:
   - If a, b in block1 and c in block2: c = 2b - a < 2px <= min(block2) -> IMPOSSIBLE!
   - If a in block1 and b, c in block2: a = 2b - c => (a mod m) in (2*S2 - S2) mod m -> IMPOSSIBLE if (2*S2 - S2) ∩ S1 = ∅!
   - If a, c in block1 and b in block2: IMPOSSIBLE since max(block1) < min(block2)!
   - If a, c in block2 and b in block1: IMPOSSIBLE since max(block1) < min(block2)!
   - If all in block1: IMPOSSIBLE since S1 is cyclic 3-AP-free (no d != 0 mod m with a, a+d, a+2d in S1)!
   - If all in block2: IMPOSSIBLE since S2 is cyclic 3-AP-free!
   THEREFORE: |S1| * r_3(x) + |S2| * r_3(y) <= r_3(2*m*x + m*y) FOR ALL x, y >= 0!!
   Even sharper! What if S2 starts at m * ceil(...) or what if there are 3 stages S1, S2, S3?!

2. Check if F104_89 violates ANY of these inequalities, AND solve the exact LP to see how high
   the provable uniform lower bound on r_3(2N)/r_3(N) jumps (beating 160/137 = 1.167883 and maybe 104/89 = 1.168539 or 6/5 = 1.20)!!
"""
from fractions import Fraction
import itertools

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

M = 54
P = 108
A = 208
g104 = [g104_89(i) for i in range(P + 1)]
assert len(g104) == P + 1
assert g104[0] == 0 and g104[P] == 0 and g104[M] == 7992

def F104(x_frac: Fraction) -> Fraction:
    """Exact continuum evaluation of F104_89(54, 54*x) = 208*(54*x) + G_interp(54*x mod 108)."""
    q_full = int(x_frac // 2)
    u = x_frac - 2 * q_full
    mu = M * u
    q = int(mu // 1)
    r = mu - q
    extra = (1 - r) * g104[q] + r * g104[q + 1]
    return A * M * x_frac + extra

assert F104(Fraction(2)) / F104(Fraction(1)) == Fraction(104, 89)
print(f"Loaded F104_89: F(1)={F104(Fraction(1))}, F(2)={F104(Fraction(2))}, ratio={F104(Fraction(2))/F104(Fraction(1))}")

# Step 1: Test 2*F(x) + F(y) <= F(6x + 3y) on F104_89!
def test_asym_lift(m, s1_size, s2_size, label=""):
    """Test s1_size * F(x) + s2_size * F(y) <= F(2*m*x + m*y) over grid of x, y."""
    worst = Fraction(10**18)
    worst_xy = None
    # Check x, y in k / (54 * m) up to 2, plus coarse up to 6
    grid = [Fraction(k, 54) for k in range(0, 109)] + [Fraction(k, 108) for k in range(1, 216, 2)]
    for x in grid:
        fx = F104(x)
        for y in grid:
            diff = F104(2 * m * x + m * y) - s1_size * fx - s2_size * F104(y)
            if diff < worst:
                worst = diff
                worst_xy = (x, y)
    print(f"  {label:30s}: {s1_size}*F(x) + {s2_size}*F(y) <= F({2*m}x + {m}y) | min slack = {float(worst):+.4f} at x={worst_xy[0]}, y={worst_xy[1]}")
    return worst < 0

print("\n=== Testing Asymmetric Modular Residue-Pair Lifts against F104_89 ===")
# Find best valid (m, |S1|, |S2|) for m = 3..25
def is_cyclic_ap3_free(m, S):
    s_set = set(S)
    for a in S:
        for d in range(1, m):
            if (a + d) % m in s_set and (a + 2 * d) % m in s_set:
                return False
    return True

# For small m, find max |S1| and max |S2| with S1, S2 cyclic 3-AP-free, disjoint, (2*S2-S2) ∩ S1 = ∅
valid_pairs = []
for m in [3, 5, 7, 9, 11, 13, 15, 17, 19]:
    # Known optimal cyclic 3-AP-free S1 for small m:
    # Let's brute force for m <= 17
    if m <= 17:
        best_s1_by_s2 = {}
        # Find all maximal cyclic 3-AP-free sets first (branch and bound)
        all_free = []
        def gen(idx, cur):
            all_free.append(tuple(cur))
            for nxt in range(idx, m):
                ok = True
                for a in cur:
                    # Check if a, nxt, and some b in cur form cyclic 3-AP or (a, nxt, a) etc.
                    # Wait: check all triples involving nxt (including 2*nxt - a, 2*a - nxt, (a+nxt)/2)
                    if (2 * nxt - a) % m == a: # order-2 step!
                        ok = False; break
                    if (2 * nxt - a) % m in cur:
                        ok = False; break
                    if (2 * a - nxt) % m in cur:
                        ok = False; break
                    # Check midpoint: 2*b ≡ a + nxt (mod m)
                    for b in cur:
                        if (2 * b) % m == (a + nxt) % m:
                            ok = False; break
                    if not ok:
                        break
                if ok:
                    cur.append(nxt)
                    gen(nxt + 1, cur)
                    cur.pop()
        if m <= 13:
            gen(0, [])
            # Normalize S1 to contain 0
            s1_list = [set(s) for s in all_free if 0 in s]
            # Keep only large S1 (size >= max_size - 1)
            max_sz = max(len(s) for s in s1_list)
            best_s2 = {}
            for s1 in s1_list:
                if len(s1) < max_sz - 1:
                    continue
                # Find largest S2 disjoint from S1 with (2*S2 - S2) ∩ S1 = ∅ and S2 cyclic 3-AP-free
                for s2_tup in all_free:
                    s2 = set(s2_tup)
                    if not s2 or (s1 & s2):
                        continue
                    # check (2*b - c) mod m not in s1 for distinct b, c in s2
                    bad = False
                    for b in s2:
                        for c in s2:
                            if b != c and ((2 * b - c) % m) in s1:
                                bad = True; break
                        if bad: break
                    if not bad:
                        k1, k2 = len(s1), len(s2)
                        if k2 > best_s2.get(k1, 0):
                            best_s2[k1] = k2
            for k1, k2 in sorted(best_s2.items(), reverse=True):
                print(f"  m={m:2d}: max |S1|={k1}, max |S2|={k2} (densities {k1}/{m}={k1/m:.4f}, {k2}/{m}={k2/m:.4f}, sum={(k1+k2)/m:.4f})")
                valid_pairs.append((m, k1, k2))

print("\nTesting discovered pairs against F104_89:")
for (m, k1, k2) in valid_pairs:
    if k1 / m >= 0.30 or k2 / m >= 0.25 or m <= 9:
        test_asym_lift(m, k1, k2, f"m={m}, ({k1},{k2})")

# Also test: Can S2 start EARLIER than 2*m*x?!
# Wait: block1 is in [0, m*x - 1]. Specifically max(block1) <= m*x - 1, min(block1) >= 0.
# Any (a, b, c) with a, b in block1, c in block2 has c = 2b - a <= 2(m*x - 1) - 0 = 2*m*x - 2!
# Wait: what if we ONLY restrict c = 2b - a mod m?!
# If (2*S1 - S1) ∩ S2 = ∅, THEN we don't need 2*m*x at all (they can overlap on [0, m*x))!
# Wait: if they can overlap on [0, m*x), then S1 ∪ S2 is cyclic 3-AP-free, which is already counted in r_3(Z/mZ)!
# What if S1 ∪ S2 is NOT cyclic 3-AP-free ONLY because of (S1, S1, S2) or (S2, S2, S1)?
# Wait: what about 2*m*x - something? No, in continuum scaling x -> inf, 2*m*x is exact.

# WAIT A SECOND!! WHAT ABOUT A NON-PERIODIC / INTERMEDIATE-SHIFT MIXED BLOCK:
# Put S1 (size k1) on [0, m*x), and S2 (size k2) on [m*x, m*x + m*y) when (2*S1 - S1) ∩ S2 = ∅ AND (2*S2 - S2) ∩ S1 = ∅?
# Wait: if BOTH (2*S1 - S1) ∩ S2 = ∅ AND (2*S2 - S2) ∩ S1 = ∅, the ONLY possible cross-AP is (S1, S2, S1) or (S2, S1, S2),
# BOTH of which are KILLED by simply putting block2 to the RIGHT of block1 (ZERO GAP!! Total length m*x + m*y)!!
# WAIT A SECOND!! CHECK IF ANY DISJOINT (S1, S2) SATISFY:
#   S1 cyclic 3-AP-free, S2 cyclic 3-AP-free, (2*S1 - S1) ∩ S2 = ∅, (2*S2 - S2) ∩ S1 = ∅, YET S1 ∪ S2 HAS (S1, S2, S1) or (S2, S1, S2)!!
print("\n=== HOLY GRAIL CHECK: Zero-Gap Adjacent Modular Blocks (|S1| f(x) + |S2| f(y) <= f(m*x + m*y)) ===")
for m in range(2, 16):
    # Check ALL subsets for m <= 11
    if m <= 12:
        # generate all cyclic 3-AP-free sets
        all_f = []
        def gen2(idx, cur):
            all_f.append(tuple(cur))
            for nxt in range(idx, m):
                ok = True
                for a in cur:
                    if (2*nxt - a) % m == a or (2*nxt - a) % m in cur or (2*a - nxt) % m in cur:
                        ok = False; break
                    for b in cur:
                        if (2*b) % m == (a + nxt) % m:
                            ok = False; break
                    if not ok: break
                if ok:
                    cur.append(nxt); gen2(nxt+1, cur); cur.pop()
        gen2(0, [])
        max_free = max(len(s) for s in all_f)
        best_sum = 0
        best_ex = None
        for s1_t in all_f:
            if not s1_t or 0 not in s1_t: continue
            s1 = set(s1_t)
            forb1 = {(2*b - a) % m for a in s1 for b in s1 if a != b}
            for s2_t in all_f:
                if not s2_t: continue
                s2 = set(s2_t)
                if s1 & s2: continue
                if forb1 & s2: continue
                forb2 = {(2*b - a) % m for a in s2 for b in s2 if a != b}
                if forb2 & s1: continue
                # Valid zero-gap! |S1| f(x) + |S2| f(y) <= f(m*x + m*y)!
                if len(s1) + len(s2) > best_sum:
                    best_sum = len(s1) + len(s2)
                    best_ex = (s1_t, s2_t)
        if best_ex:
            s1_t, s2_t = best_ex
            print(f"  m={m:2d} (r_3(Z/m)={max_free}): ZERO-GAP |S1|={len(s1_t)}, |S2|={len(s2_t)}, sum={best_sum} | S1={s1_t}, S2={s2_t}")
            if len(s1_t) + len(s2_t) > max_free:
                # Test |S1| F(x) + |S2| F(y) <= F(m*x + m*y) against F104_89!
                worst = Fraction(10**18)
                worst_xy = None
                grid = [Fraction(k, 54) for k in range(0, 109)]
                for x in grid:
                    fx = F104(x)
                    for y in grid:
                        d = F104(m*x + m*y) - len(s1_t)*fx - len(s2_t)*F104(y)
                        if d < worst:
                            worst = d; worst_xy = (x, y)
                print(f"     ---> vs F104_89: min slack = {float(worst):+.4f} at x={worst_xy[0]}, y={worst_xy[1]}")
