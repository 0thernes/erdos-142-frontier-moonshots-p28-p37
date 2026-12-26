# Erdős Problem #142 — Eight Frontier Moonshots Master Campaign Summary

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`)
- **Date:** December 26, 2026
- **Repository Suite:** `0thernes/erdos-142-frontier-moonshots-p28-p37` (companion repos: `erdos-142-sa3-952-alln-lean4`, `erdos-142-e35-universal-bridge-lean4`)
- **Licenses:** Apache-2.0 (Lean 4 / Python / C++ / Rust code), CC-BY-4.0 (preprints and documentation)

> **Honest Verification & Epistemic Boundary:** **Erdős Problem #142 remains OPEN worldwide.** None of the eight manuscripts below has undergone formal external peer review. AI-assisted proof engineering, computational verification, and LaTeX typesetting were used under human mathematical direction, with every formal theorem independently checked by the Lean 4.35.0 kernel strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

---

## Executive Integrity Scorecard (8 / 8 Tracks Verified)

| Track | Target (Atlas Point) | Lean Framework | Lean Files | Forbidden Tokens | Audited Theorems (`AXIOMS.txt`) | Oracle Status | Paper PDF | SHA-256 Manifest |
|---|---|---|---:|---:|---:|---|---|---|
| **P26** | All-$N$ Round-3 Sherali--Adams $\mathrm{SA}_3(H_3(N)) \ge \frac{952}{2475}N$ | Zero-Mathlib Lean 4.35.0 | 26 | **0** | **12** (0 bad; 5 choice-free) | `ALL_PASSED` | `paper/main.pdf` (4 pp, 0 warn) | 49/49 |
| **P27** | Erratum E35 Universal All-$n \ge 4$ Unification ($L_3^+$ Cap-Set Sandwich) | Lean 4.35.0 + Mathlib | 29 | **0** | **15** (0 bad; 2 choice-free) | `ALL_PASSED` | `paper/main.pdf` (4 pp, 0 warn) | 45/45 |
| **P28** | All-Order `LasserreMask.Expansion` Instantiation (Fourier-Mixture SoS) | Lean 4.35.0 + Mathlib | 14 | **0** | **10** (0 bad) | `ALL_PASSED` | `paper/main.pdf` | 12/12 |
| **P31** | Exact Quarter-Power Wall ($s = 1/4$) & ATG Scaling Barrier | Lean 4.35.0 + Mathlib | 7 | **0** | **53** (0 bad) | `ALL_PASSED` | `paper/main.pdf` | 16/16 |
| **P32** | $r_3(212) \in \{43,44\}$ Structural Reductions, 23.47B Exhaustion & `cake_lpr` LRAT | Zero-Mathlib Lean 4.35.0 + `cake_lpr` | 2 | **0** | **10** (0 bad; 7 choice-free) | `ALL_PASSED` | `paper/main.pdf` (4 pp) | 14/14 |
| **P34** | Zero-Gap Minimax Closure at $160/137$ for Functional Doubling Bounds | Zero-Mathlib Lean 4.35.0 | 7 | **0** | **13** (0 bad; 5 choice-free) | `ALL_PASSED` | `paper/main.pdf` (5 pp) | 16/16 |
| **P35** | Full Lean 4 + Mathlib Ellenberg--Gijswijt ($2.756^n$) + ATG Lemma 4.3 Bridge | Lean 4.35.0 + Mathlib | 8 | **0** | **42** (0 bad) | Verified Data | `paper/main.pdf` | 16/16 |
| **P37** | Morris--Ortega--Rué Question 7.1 Log-Density-1 Scale Regularity & Container Bridge | Lean 4.35.0 + Mathlib | 7 | **0** | **46** (0 bad) | `ALL_PASSED` | `paper/main.pdf` | 18/18 |
| **TOTAL** | **All 8 Frontier Moonshots** | **Lean 4.35.0** | **100** | **0** | **201** | **8/8 Passed** | **8/8 Compiled** | **186/186** |

---

## Track-by-Track Scientific Results & Exact Scope Boundaries

### 1. Point 26 (`P26_SA3_AllN_Lean4`) — Unconditional All-$N$ Round-3 Sherali--Adams Lower Bound $\frac{952}{2475}$
- **Headline Theorems:** `SA3AllN.sa3_952_symFeasible_all_N`, `SA3AllN.sa3_952_beats_three_eighths_all_N`, `SA3AllN.lift8_952_all_nonneg`.
- **Result:** Constructs an explicit integer-scaled ($D = 49{,}500$), affine-invariant, 6-ratio pseudo-distribution `y952` and proves inside pure-kernel zero-Mathlib Lean 4.35.0 that it is permutation-invariant and Round-3 Sherali--Adams feasible on $H_3(N)$ for **every** $N \in \mathbb{N}$ simultaneously, with singleton sum $19{,}040 N$, proving $\mathrm{SA}_3(H_3(N))/N \ge 952/2475 \approx 0.384646$ (exceeding $3/8$ by $191/19{,}800$ and $1/3$ by $127/2475$).
- **Independent Verification:** `verify_sa3_allN_oracle.py` exhaustively brute-forces all $27{,}624$ SA$_3$ atoms and $149{,}539$ Round-3 3-AP lifts for $N = 1 \dots 12$ (`min_atom = 0`, `min_lift = 0`, $1{,}621$ tight zero atoms, $8{,}613$ tight zero lifts); `AdversarialTests.lean` checks non-vacuity at $N = 1000$ and rejects nonzero 3-AP moments and overdensity singletons.
- **Boundary:** Establishes a lower bound on the Round-3 LP relaxation $\mathrm{SA}_3(H_3(N))$; does not determine whether $952/2475$ is the exact asymptotic limit or affect higher rounds $r \ge 4$.

### 2. Point 27 (`P27_E35_Universal_Bridge`) — Unconditional All-$n \ge 4$ Unification of Erratum E35
- **Headline Theorems:** `E35UniversalBridge.feasibleL3PlusF3_implies_shearFourier_all_n_ge_4`, `E35UniversalBridge.lasserre3_capset_upper_from_FeasibleL3PlusF3_all_n_ge_4`, `E35UniversalBridge.lasserre3_strict_separation_from_FeasibleL3PlusF3_all_n_ge_4`, `E35UniversalBridge.lasserre3_unified_sandwich_all_n_ge_4`.
- **Result:** Closes Erratum E35 unconditionally across every dimension $n \ge 4$ via $\mathrm{AGL}(n,\mathbb{F}_3)$ Reynolds averaging and recursive $\mathrm{GL}(n-2,\mathbb{F}_3)$-invariant tree evaluation (`BlockS3`, `BlockM6` with multiplier $18q^2$, `BlockM2` with multiplier $54q^2$). On the single unified predicate `FeasibleL3PlusF3`, proves
  $$\frac{1}{6}\,3^n \;\le\; L_3^+(H_3(\mathbb{F}_3^n)) \;\le\; \left(\frac{47}{200} + \frac{99}{200\cdot 3^{n-2}}\right) 3^n \;\le\; \frac{29}{100}\,3^n \;<\; \frac{1}{3}\,3^n \qquad (\forall n \ge 4).$$
- **Independent Verification:** `AdversarialTests.lean` proves non-vacuity at $n = 5$ and strictly rejects density $1/3$ ($\forall n \ge 4$) and $26/100$ ($n = 5$); `verify_e35_oracle.py` validates exact rational bounds ($n = 4 \dots 12$) and scans 29 Lean files (`0` violations).
- **Boundary:** Characterizes the Degree-6 Lasserre relaxation $L_3^+(H_3(\mathbb{F}_3^n))$; does not improve $r_3(\mathbb{F}_3^n)$ beyond Ellenberg--Gijswijt.

### 3. Point 28 (`P28_LasserreMask_Instantiation`) — Direct Instantiation of `LasserreMask.Expansion`
- **Headline Theorems:** `LasserreMaskInstantiation.buildGenuineExpansion`, `LasserreMaskInstantiation.lasserreMask_expansion_all_orders`, `LasserreMaskInstantiation.panel_genuine_energies`.
- **Result:** Directly instantiates the all-order SoS Fourier-mixture `LasserreMask.Expansion` interface without loopholes, verifying Parseval energy and rational product profiles in Lean 4.35.0 + Mathlib.
- **Boundary:** Formalizes the all-order Lasserre Fourier-mixture obstruction framework; does not solve Erdős #142.

### 4. Point 31 (`P31_QuarterWall_Attack`) — Exact Quarter-Power Wall ($s = 1/4$) & ATG Scaling Barrier
- **Headline Theorems:** `QuarterWall.allSubquarter_of_superSubquarter`, `QuarterWall.superSubquarter_of_constantQuarter`, plus 51 companion hierarchy, separation, and Arithmetic Tensor Geometry (ATG) scaling-barrier theorems (53 total audited).
- **Result:** Machine-checks the exact logical separation between `AllSubquarter`, `SuperSubquarter`, `ConstantQuarterBound`, and `LogLogPower` profiles, together with an explicit ATG scaling obstruction.
- **Boundary:** Formalizes obstructions and hierarchy separations around the $s = 1/4$ wall; eliminating $\eta > 0$ for the true integer Roth function $r_3(N)$ remains open.

### 5. Point 32 (`P32_R3_212_SAT_LRAT`) — $r_3(212) \in \{43, 44\}$ Structural & Verified-LRAT Frontier
- **Headline Theorems:** `Point32Reduction.normalize_pair_axis`, `Point32Reduction.orbit_partition_212`, `Point32Reduction.unpaired_ge_12_of_pairs_le_16`, `Point32Reduction.forced_endpoints_of_r3_211`, `Point32Reduction.prefix_suffix_pinch`, `Point32Reduction.symmetry_break_half`.
- **Result:** Combines 10 kernel-checked Lean 4 reductions, a 255,000× reflection-core exhaustion through $K = 17$ across $23{,}474{,}137{,}859$ shifted placements (C++20/OpenMP cross-checked bit-for-bit against safe Rust), 10 formally verified CakeML `cake_lpr` (`VERIFIED UNSAT`) LRAT proofs (unrestricted ladder $N \le 100$ plus 3 sharp saturated-prefix cubes on $[212]$), and 87.1M-step Tabu+SA search.
- **Boundary:** Unrestricted $r_3(212) \in \{43, 44\}$ remains open (estimated $10^4$–$10^5$ CPU-hours cluster cube-and-conquer); no C++/Rust/heuristic search output is assumed as a Lean axiom.

### 6. Point 34 (`P34_Doubling_5_4_Attack`) — Zero-Gap Minimax Closure at $160/137$
- **Headline Theorems:** `ZeroGapDoubling160.zero_gap_minimax_160_137`, `ZeroGapDoubling160.six_fifths_and_five_fourths_blocked`, `ZeroGapDoubling160.free3_asym_mod3_true`, `ZeroGapDoubling160.F160_137_all_stanley_lifts`.
- **Result:** Diagnoses why $M = 54$ stalled at $104/89$ (fractional Stanley constraint at $40/3$) and closes the functional doubling minimax gap to exact zero ($160/137 = 160/137$) on $M = 162$ ($P = 324$) simultaneously obeying monotonicity, subadditivity, separated gluing, all Stanley lifts ($\forall a \ge 1$), 25 cyclic modular lifts, and the new asymmetric mod-3 law $2r_3(x) + r_3(y) \le r_3(6x+3y)$.
- **Boundary:** Proves a sharp zero-gap impossibility barrier for the entire functional-axiomatic calculus; whether the true integer sequence obeys $r_3(2N) \ge \frac{5}{4}r_3(N)$ for all $N \ge 1$ remains open.

### 7. Point 35 (`P35_EllenbergGijswijt_Mathlib`) — Full Lean 4 + Mathlib Ellenberg--Gijswijt ($2.756^n$) + ATG Lemma 4.3
- **Headline Theorems:** 42 audited Lean 4 + Mathlib theorems covering `sliceRank`, `isThreeAPFree_iff_threeAPFree`, exact monomial counts, rational certificates ($c^* < 2.75510462 < 2.756$, Bernoulli threshold $N_0 = 6157$, AM-GM lower barrier $2.755 < c^*$), odd-prime savings, and the OpenAI ATG Lemma 4.3 Behrend-to-triangle-tensor bridge.
- **Boundary:** Full Mathlib-integrated formalization of Ellenberg--Gijswijt and ATG Lemma 4.3 bridge; does not improve the cap-set base constant below $c^* \approx 2.7551046$.

### 8. Point 37 (`P37_MOR_Q71_Attack`) — Morris--Ortega--Rué Question 7.1 Container & Scale-Regularity Bridge
- **Headline Theorems:** 46 audited Lean 4 + Mathlib theorems establishing log-density-1 scale regularity, hereditary/two-extremizer lower bounds (`hereditary_I3_lower`, `two_extremizers_three_halves_I3_lower`), and conditional every-$n$ container bridges for Morris--Ortega--Rué Question 7.1.
- **Boundary:** Unconditional resolution of Morris--Ortega--Rué Question 7.1 for every $n$ in full generality remains open; proved bridges state all hypotheses explicitly.
