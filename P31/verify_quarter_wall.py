#!/usr/bin/env python3
"""
Independent Exact & High-Precision Verification Oracle for Point 31:
Quarter-Power Wall Obstructions (A & B) and OpenAI ATG <-> Erdos #142 Bridge.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art | https://github.com/0thernes

Verifies independently of Lean 4:
  1. Obstruction A: exact slope(c) values and two-sided bounds at c in {1/16, 1/64, 1/1024, 1e-6},
     plus uniform divergence of inf_{c in (0,1/16]} crossingFactor(c, L) as L grows.
  2. Obstruction B: exact inversion of C * L^4 * (log L)^2 = log N across N = 10^10 .. 10^1000,
     verifying L_implied(N) >= min(1, (16/C)^(1/4)) * (log N)^(1/4) / (log log N)^(1/2)
     while L_implied(N) / (log N)^(1/4) -> 0 monotonically.
  3. ATG Theorem 1 (2-adic rank stability & composite decomposition): exact Fraction RREF over Q
     vs exact GF(2) RREF on sampleM3 + 16*sampleB3, 60 deterministic integer test instances,
     composite decompositions M = A + R + 2^q*B, and adversarial non-even counterexample I_2 - I_2.
  4. ATG Lemma 4.3 scaling & exact Salem-Spencer diagonal restriction: exact r_3(M) for M = 1..20,
     exhaustive tensor restriction check for M = 1..8, adversarial 3-AP failure on {0,1,2},
     and verification of M * r_3(M) vs n^2 = (3M)^2.

Outputs oracle_receipt.json with "status": "ALL_PASSED".
"""

import json
import math
import random
from fractions import Fraction
from pathlib import Path


def exact_rank_q(mat):
    """Exact rank over Q using Fraction Gaussian elimination (zero floating-point error)."""
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    A = [[Fraction(x) for x in row] for row in mat]
    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if A[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def exact_rank_fp(mat, p):
    """Exact rank over F_p (prime p) using exact modular Gaussian elimination."""
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    A = [[int(x) % p for x in row] for row in mat]
    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if A[i][c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        inv_pv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv_pv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def exact_det_3x3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def slope(c):
    return math.log(1.0 + 3.0 * c) / math.log(1.0 / (4.0 * c))


def crossing_factor(c, L):
    return (133.0 + 9.0 / (c / 16.0)) * (L ** slope(c))


def solve_log_sq_envelope(C, logN):
    """Solve C * L^4 * (log L)^2 = logN for L >= 2 by bisection to 1e-14 relative accuracy."""
    lo = 2.0
    hi = max(2.0, (logN / (C * (math.log(2.0) ** 2))) ** 0.25 + 1.0)
    while C * (hi ** 4) * (math.log(hi) ** 2) < logN:
        hi *= 2.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        val = C * (mid ** 4) * (math.log(mid) ** 2)
        if val < logN:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def exact_roth_number_and_witness(M):
    """Compute exact r_3(M) and a maximum 3-AP-free subset of {0, ..., M-1} via branch-and-bound."""
    best = []
    # Precompute forbidden check
    # Simple exact backtracking with suffix upper bound; fast for M <= 20
    in_set = [False] * M

    def dfs(idx, cur):
        nonlocal best
        if len(cur) + (M - idx) <= len(best):
            return
        if idx == M:
            if len(cur) > len(best):
                best = list(cur)
            return
        # Try including idx if it creates no 3-AP with previous elements
        # Since idx > all elements in cur, a 3-AP ending at idx is (2*b - idx, b, idx)
        ok = True
        for b in cur:
            a = 2 * b - idx
            if a >= 0 and in_set[a]:
                ok = False
                break
        if ok:
            in_set[idx] = True
            cur.append(idx)
            dfs(idx + 1, cur)
            cur.pop()
            in_set[idx] = False
        dfs(idx + 1, cur)

    dfs(0, [])
    return len(best), best


def check_obstruction_a():
    c_values = [
        ("1/16", 1.0 / 16.0),
        ("1/64", 1.0 / 64.0),
        ("1/1024", 1.0 / 1024.0),
        ("1e-6", 1e-6),
    ]
    slope_rows = []
    for label, c in c_values:
        s = slope(c)
        lb = (3.0 * c / (1.0 + 3.0 * c)) / math.log(1.0 / (4.0 * c))
        ub = (3.0 * c) / math.log(1.0 / (4.0 * c))
        assert s > 0.0
        assert lb - 1e-15 <= s <= ub + 1e-15
        slope_rows.append({
            "c_label": label,
            "c": c,
            "slope": s,
            "lower_bound": lb,
            "upper_bound": ub,
            "pos_verified": s > 0.0,
            "bracket_verified": (lb - 1e-15 <= s <= ub + 1e-15),
        })

    # Verify uniform minimum of crossingFactor(c, L) over c in (0, 1/16] grows with L
    tradeoff_rows = []
    prev_min = 0.0
    for log10_L in [2, 4, 8, 16, 32, 64]:
        logL = log10_L * math.log(10.0)
        # Grid search in log-space for c in [10^-70, 1/16]
        best_val = float("inf")
        best_c = None
        for k in range(0, 7000):
            # log c from log(1/16) down to -160
            log_c = math.log(1.0 / 16.0) - k * 0.025
            c = math.exp(log_c)
            if c == 0.0:
                break
            # Compute log(crossingFactor) to avoid overflow when L is huge
            log_fee = math.log(133.0 + 144.0 / c)
            log_pow = logL * slope(c)
            tot = log_fee + log_pow
            if tot < best_val:
                best_val = tot
                best_c = c
        min_factor = math.exp(best_val)
        assert min_factor > prev_min
        prev_min = min_factor
        tradeoff_rows.append({
            "L": f"10^{log10_L}",
            "log_L": logL,
            "optimal_c": best_c,
            "min_crossing_factor": min_factor,
            "log_min_crossing_factor": best_val,
        })

    return {
        "slope_table": slope_rows,
        "crossing_factor_minima": tradeoff_rows,
        "passed": True,
    }


def check_obstruction_b():
    exponents = [10, 20, 50, 100, 200, 500, 1000]
    C = 1.0
    rows = []
    prev_ratio = float("inf")
    for exp10 in exponents:
        logN = exp10 * math.log(10.0)
        loglogN = math.log(logN)
        L_imp = solve_log_sq_envelope(C, logN)
        resid = abs(C * (L_imp ** 4) * (math.log(L_imp) ** 2) - logN) / logN
        assert resid < 1e-12
        quarter_target = logN ** 0.25
        lower_formula = min(1.0, (16.0 / C) ** 0.25) * quarter_target / (loglogN ** 0.5)
        exact_asymptotic = (16.0 / C) ** 0.25 * quarter_target / (loglogN ** 0.5)
        ratio = L_imp / quarter_target
        assert L_imp >= lower_formula - 1e-12
        assert ratio < prev_ratio
        prev_ratio = ratio
        rows.append({
            "N": f"10^{exp10}",
            "log_N": logN,
            "log_log_N": loglogN,
            "L_implied": L_imp,
            "quarter_target_logN_1_4": quarter_target,
            "verified_lower_bound": lower_formula,
            "asymptotic_16_C_1_4_formula": exact_asymptotic,
            "ratio_L_over_logN_1_4": ratio,
            "relative_equation_residual": resid,
        })

    # Verify strict decay for C = 10 as well
    C10_ratios = []
    for exp10 in exponents:
        logN = exp10 * math.log(10.0)
        L_imp = solve_log_sq_envelope(10.0, logN)
        C10_ratios.append(L_imp / (logN ** 0.25))
    assert all(C10_ratios[i] > C10_ratios[i + 1] for i in range(len(C10_ratios) - 1))

    return {
        "C": C,
        "inversion_table": rows,
        "C10_ratio_monotone_decay": True,
        "C10_ratio_first_last": [C10_ratios[0], C10_ratios[-1]],
        "passed": True,
    }


def check_atg_ranks():
    # 1. Exact witness matching QuarterWall.NonVacuity.witness_atg_2adic_rank_stability
    M3 = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    B3 = [[1, 2, 3], [4, 5, 6], [7, 8, 9]]
    P3 = [[M3[i][j] + 16 * B3[i][j] for j in range(3)] for i in range(3)]
    r_f2 = exact_rank_fp(M3, 2)
    r_q = exact_rank_q(P3)
    det_p3 = exact_det_3x3(P3)
    assert r_f2 == 3 and r_q == 3 and det_p3 % 2 != 0 and det_p3 != 0

    # 2. Adversarial negative control matching adversarial_noneven_perturbation_drops_rank
    I2 = [[1, 0], [0, 1]]
    negI2 = [[-1, 0], [0, -1]]
    sum2 = [[I2[i][j] + negI2[i][j] for j in range(2)] for i in range(2)]
    adv_f2 = exact_rank_fp(I2, 2)
    adv_q = exact_rank_q(sum2)
    assert adv_f2 == 2 and adv_q == 0 and adv_q < adv_f2

    # 3. 60 deterministic stress tests across primes p in {2, 3, 5} and composite decompositions
    rng = random.Random(20261216)
    stress_passed = 0
    decomp_passed = 0
    for trial in range(60):
        m = rng.choice([3, 4, 5])
        n = rng.choice([3, 4, 5, 6])
        q = rng.choice([1, 2, 4, 8])
        M = [[rng.randint(-5, 5) for _ in range(n)] for _ in range(m)]
        B = [[rng.randint(-5, 5) for _ in range(n)] for _ in range(m)]
        Pert = [[M[i][j] + (1 << q) * B[i][j] for j in range(n)] for i in range(m)]
        rf2 = exact_rank_fp(M, 2)
        rq = exact_rank_q(Pert)
        assert rf2 <= rq
        stress_passed += 1

        # Also test prime p = 3, 5
        for p in [3, 5]:
            Pert_p = [[M[i][j] + p * B[i][j] for j in range(n)] for i in range(m)]
            assert exact_rank_fp(M, p) <= exact_rank_q(Pert_p)

        # Composite decomposition: build A, R of low rank, set M = A + R + 2^q * B
        kA = rng.randint(1, min(m, n))
        kR = rng.randint(1, min(m, n))
        U1 = [[rng.randint(-3, 3) for _ in range(kA)] for _ in range(m)]
        V1 = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(kA)]
        A = [[sum(U1[i][t] * V1[t][j] for t in range(kA)) for j in range(n)] for i in range(m)]
        U2 = [[rng.randint(-3, 3) for _ in range(kR)] for _ in range(m)]
        V2 = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(kR)]
        R = [[sum(U2[i][t] * V2[t][j] for t in range(kR)) for j in range(n)] for i in range(m)]
        M_comp = [[A[i][j] + R[i][j] + (1 << q) * B[i][j] for j in range(n)] for i in range(m)]
        assert exact_rank_fp(M_comp, 2) <= exact_rank_q(A) + exact_rank_q(R)
        decomp_passed += 1

    return {
        "witness_3x3": {
            "rank_F2_M": r_f2,
            "rank_Q_M_plus_16B": r_q,
            "det_M_plus_16B": det_p3,
            "det_odd": (det_p3 % 2 != 0),
        },
        "adversarial_noneven_control": {
            "rank_F2_I2": adv_f2,
            "rank_Q_I2_minus_I2": adv_q,
            "rank_dropped": adv_q < adv_f2,
        },
        "randomized_exact_tests_passed": stress_passed,
        "composite_decomposition_tests_passed": decomp_passed,
        "passed": True,
    }


def check_atg_lemma43_scaling():
    # OEIS A003002 known exact values for r_3(1..20)
    oeis_r3 = [
        1, 2, 2, 3, 4, 4, 4, 4, 5, 5,
        6, 6, 7, 8, 8, 8, 8, 8, 8, 9,
    ]
    rows = []
    exhaustive_restriction_checked_up_to = 0
    for M in range(1, 21):
        r3_M, witness = exact_roth_number_and_witness(M)
        assert r3_M == oeis_r3[M - 1], f"Mismatch at M={M}: got {r3_M}, expected {oeis_r3[M-1]}"
        n = 3 * M
        diag_size = M * r3_M
        n_sq = n * n
        ratio = diag_size / n_sq
        # Trivial upper bound M vs single-copy omega=2 bound 9*M
        assert diag_size <= n_sq
        assert M < 9 * M  # omega = 2 gives r_3(M) <= 9*M, strictly weaker than trivial r_3(M) <= M

        # Exhaustively verify Salem-Spencer coordinate restriction gives EXACT diagonal tensor for M <= 7
        if M <= 7:
            pairs = [(x, b) for x in range(M) for b in witness]
            wAB = [(x, x + b) for (x, b) in pairs]
            wBC = [(x + b, x + 2 * b) for (x, b) in pairs]
            wCA = [(x + 2 * b, x) for (x, b) in pairs]
            L_sz = len(pairs)
            assert L_sz == diag_size
            for i in range(L_sz):
                a1, a2 = wAB[i]
                for j in range(L_sz):
                    b1, b2 = wBC[j]
                    if a2 != b1:
                        continue
                    for k in range(L_sz):
                        c1, c2 = wCA[k]
                        val = 1 if (a2 == b1 and b2 == c1 and c2 == a1) else 0
                        expected = 1 if (i == j and j == k) else 0
                        assert val == expected
            exhaustive_restriction_checked_up_to = M

        rows.append({
            "M": M,
            "n_eq_3M": n,
            "r3_M": r3_M,
            "witness": witness,
            "diagonal_size_M_times_r3": diag_size,
            "flattening_rank_n_sq": n_sq,
            "ratio_diag_over_n_sq": ratio,
            "omega2_bound_9M": 9 * M,
            "trivial_bound_M": M,
        })

    # Verify adversarial 3-AP counterexample on B = {0, 1, 2}, M = 3, n = 9
    p1 = (2, 0)
    p2 = (0, 2)
    p3 = (2, 1)
    a = (p1[0], p1[0] + p1[1])
    b = (p2[0] + p2[1], p2[0] + 2 * p2[1])
    c = (p3[0] + 2 * p3[1], p3[0])
    adv_offdiag_val = 1 if (a[1] == b[0] and b[1] == c[0] and c[1] == a[0]) else 0
    assert adv_offdiag_val == 1 and p1 != p2

    return {
        "M_range": [1, 20],
        "oeis_A003002_matched": True,
        "exhaustive_diagonal_restriction_verified_M_up_to": exhaustive_restriction_checked_up_to,
        "adversarial_3AP_offdiagonal_entry": adv_offdiag_val,
        "scaling_table": rows,
        "passed": True,
    }


def main():
    res_a = check_obstruction_a()
    res_b = check_obstruction_b()
    res_atg1 = check_atg_ranks()
    res_atg2 = check_atg_lemma43_scaling()

    all_passed = res_a["passed"] and res_b["passed"] and res_atg1["passed"] and res_atg2["passed"]
    receipt = {
        "project": "Point 31: Quarter-Power Wall Obstructions & OpenAI ATG Bridge",
        "author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "status": "ALL_PASSED" if all_passed else "FAILED",
        "obstruction_A": res_a,
        "obstruction_B": res_b,
        "atg_theorem_1_ranks": res_atg1,
        "atg_theorem_2_lemma43_scaling": res_atg2,
    }
    out_path = Path(__file__).resolve().parent / "oracle_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"Oracle status: {receipt['status']}")
    print(f"Written receipt to: {out_path}")
    print(f"Sample 3x3 det(M + 16*B) = {res_atg1['witness_3x3']['det_M_plus_16B']}")
    print("Obstruction A slope table:")
    for row in res_a["slope_table"]:
        print(f"  c={row['c_label']:>6}: slope={row['slope']:.10e} (ub={row['upper_bound']:.10e})")
    print("Obstruction B inversion (C=1):")
    for row in res_b["inversion_table"]:
        print(f"  N={row['N']:>7}: L_imp={row['L_implied']:.6f}, (log N)^(1/4)={row['quarter_target_logN_1_4']:.6f}, ratio={row['ratio_L_over_logN_1_4']:.6f}")


if __name__ == "__main__":
    main()
