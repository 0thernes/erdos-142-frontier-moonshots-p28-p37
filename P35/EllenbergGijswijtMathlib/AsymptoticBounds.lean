import EllenbergGijswijtMathlib.PolynomialMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chernoff / Generating-Function Bounds and Asymptotic Cap-Set Constants

This file proves:

* `monomialCount_le_real`: exact Chernoff / generating-function upper bound
  `(monomialCount p n d : ℝ) ≤ x ^ (-(d : ℝ)) * (∑ j ∈ Finset.range p, x ^ j) ^ n`
  for every `p, n, d : ℕ` and `x ∈ (0, 1]`.
* `capset_upper_275510462` and `capset_upper_2755105` (Theorem A):
  `(A.card : ℝ) ≤ 3 * (2.755105 : ℝ) ^ n` (and even `3 * (2.75510462 : ℝ) ^ n`) for every
  cap set `A ⊆ (Fin n → ZMod 3)`.
* `capset_upper_three_mul_2756` (Theorem B):
  `(A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n` for every cap set `A ⊆ (Fin n → ZMod 3)`.
* `capset_le_2756_of_ge` and `capset_eventually_le_2756` (Theorem C — Ellenberg–Gijswijt
  Corollary 5): `(A.card : ℝ) ≤ (2.756 : ℝ) ^ n` for all `n ≥ 6157`, as well as
  `Filter.atTop` and `Asymptotics.IsLittleO` (`o(2.756^n)`) forms.
* `threeAPFree_general_prime_exp_saving` (Theorem D): for every odd prime `p ≥ 3`, there
  exists `c_p ∈ (0, p)` such that every 3-AP-free `A ⊆ (Fin n → ZMod p)` satisfies
  `(A.card : ℝ) ≤ 3 * c_p ^ n`.
-/

namespace EllenbergGijswijt

open scoped BigOperators Asymptotics
open Finset Filter

section ChernoffBound

/-- Exact generating-function identity:
`(∑ j ∈ Finset.range p, x ^ j) ^ n = ∑ e : Fin n → Fin p, x ^ (∑ i, (e i : ℕ))`. -/
lemma sum_range_pow_eq_sum_exp (p n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range p, x ^ j) ^ n =
      ∑ e : Fin n → Fin p, x ^ (∑ i : Fin n, (e i : ℕ)) := by
  have h1 : ∑ j ∈ Finset.range p, x ^ j = ∑ j : Fin p, x ^ (j : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun j => x ^ j) p).symm
  rw [h1]
  calc (∑ j : Fin p, x ^ (j : ℕ)) ^ n
      = ∏ _i : Fin n, ∑ j : Fin p, x ^ (j : ℕ) := by simp
    _ = ∑ e : Fin n → Fin p, ∏ i : Fin n, x ^ (e i : ℕ) := Fintype.prod_sum _
    _ = ∑ e : Fin n → Fin p, x ^ (∑ i : Fin n, (e i : ℕ)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.prod_pow_eq_pow_sum]

/-- Multiplicative Chernoff / generating-function bound for `monomialCount`:
for `0 < x ≤ 1`, `x ^ d * (monomialCount p n d : ℝ) ≤ (∑ j ∈ Finset.range p, x ^ j) ^ n`. -/
theorem pow_mul_monomialCount_le_real (p n d : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ d * (monomialCount p n d : ℝ) ≤ (∑ j ∈ Finset.range p, x ^ j) ^ n := by
  rw [sum_range_pow_eq_sum_exp]
  have hsub : ∑ e ∈ boundedExponents p n d, x ^ (∑ i : Fin n, (e i : ℕ)) ≤
      ∑ e : Fin n → Fin p, x ^ (∑ i : Fin n, (e i : ℕ)) :=
    Finset.sum_le_univ_sum_of_nonneg (fun e => pow_nonneg hx0.le _)
  have hlow : x ^ d * (monomialCount p n d : ℝ) ≤
      ∑ e ∈ boundedExponents p n d, x ^ (∑ i : Fin n, (e i : ℕ)) := by
    calc x ^ d * (monomialCount p n d : ℝ)
        = ∑ _e ∈ boundedExponents p n d, x ^ d := by
            unfold monomialCount
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ boundedExponents p n d, x ^ (∑ i : Fin n, (e i : ℕ)) := by
            refine Finset.sum_le_sum fun e he => ?_
            simp only [boundedExponents, Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact pow_le_pow_of_le_one hx0.le hx1 he
  exact hlow.trans hsub

/-- Real Chernoff / generating-function upper bound in `x ^ (-(d : ℝ))` form:
`(monomialCount p n d : ℝ) ≤ x ^ (-(d : ℝ)) * (∑ j ∈ Finset.range p, x ^ j) ^ n`. -/
theorem monomialCount_le_real (p n d : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (monomialCount p n d : ℝ) ≤
      x ^ (-(d : ℝ)) * (∑ j ∈ Finset.range p, x ^ j) ^ n := by
  have hmul := pow_mul_monomialCount_le_real p n d hx0 hx1
  have hxd_pos : 0 < x ^ d := pow_pos hx0 d
  have h1 : (monomialCount p n d : ℝ) ≤ (x ^ d)⁻¹ * (∑ j ∈ Finset.range p, x ^ j) ^ n := by
    rw [inv_mul_eq_div, le_div_iff₀ hxd_pos, mul_comm]
    exact hmul
  have hrpow : x ^ (-(d : ℝ)) = (x ^ d)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  rwa [hrpow]

/-- Cube-form generating-function bound for `d = (p - 1) * n / 3`, avoiding fractional exponents:
`(monomialCount p n ((p - 1) * n / 3) : ℝ) ^ 3 ≤ ((∑ j < p, x ^ j) ^ 3 / x ^ (p - 1)) ^ n`. -/
theorem monomialCount_cube_le_real (p n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (monomialCount p n ((p - 1) * n / 3) : ℝ) ^ 3 ≤
      ((∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1)) ^ n := by
  set d := (p - 1) * n / 3
  have h3d : 3 * d ≤ (p - 1) * n := Nat.mul_div_le ((p - 1) * n) 3
  have hxpow : x ^ ((p - 1) * n) ≤ (x ^ d) ^ 3 := by
    rw [← pow_mul, mul_comm d 3]
    exact pow_le_pow_of_le_one hx0.le hx1 h3d
  have hbase := pow_mul_monomialCount_le_real p n d hx0 hx1
  have hm_nonneg : (0 : ℝ) ≤ (monomialCount p n d : ℝ) := Nat.cast_nonneg _
  have hcube : ((x ^ d) * (monomialCount p n d : ℝ)) ^ 3 ≤
      ((∑ j ∈ Finset.range p, x ^ j) ^ n) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx0.le d) hm_nonneg) hbase 3
  have h1 : (monomialCount p n d : ℝ) ^ 3 * x ^ ((p - 1) * n) ≤
      ((∑ j ∈ Finset.range p, x ^ j) ^ 3) ^ n := by
    calc (monomialCount p n d : ℝ) ^ 3 * x ^ ((p - 1) * n)
        ≤ (monomialCount p n d : ℝ) ^ 3 * (x ^ d) ^ 3 :=
            mul_le_mul_of_nonneg_left hxpow (pow_nonneg hm_nonneg 3)
      _ = ((x ^ d) * (monomialCount p n d : ℝ)) ^ 3 := by ring
      _ ≤ ((∑ j ∈ Finset.range p, x ^ j) ^ n) ^ 3 := hcube
      _ = ((∑ j ∈ Finset.range p, x ^ j) ^ 3) ^ n := by
            rw [← pow_mul, ← pow_mul, mul_comm n 3]
  have hdenom_pos : 0 < (x ^ (p - 1)) ^ n := pow_pos (pow_pos hx0 (p - 1)) n
  rw [div_pow, le_div_iff₀ hdenom_pos]
  rwa [pow_mul x (p - 1) n] at h1

/-- Rational-certificate criterion: if `(∑ j < p, x ^ j) ^ 3 ≤ B ^ 3 * x ^ (p - 1)` for some
`x ∈ (0, 1]` and `B ≥ 0`, then `(monomialCount p n ((p - 1) * n / 3) : ℝ) ≤ B ^ n`. -/
theorem monomialCount_le_base_pow (p n : ℕ) {x B : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hB0 : 0 ≤ B)
    (hcert : (∑ j ∈ Finset.range p, x ^ j) ^ 3 ≤ B ^ 3 * x ^ (p - 1)) :
    (monomialCount p n ((p - 1) * n / 3) : ℝ) ≤ B ^ n := by
  have hcube := monomialCount_cube_le_real p n hx0 hx1
  have hxp_pos : 0 < x ^ (p - 1) := pow_pos hx0 (p - 1)
  have hratio : (∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1) ≤ B ^ 3 :=
    (div_le_iff₀ hxp_pos).mpr hcert
  have hratio_nonneg : 0 ≤ (∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1) :=
    div_nonneg (pow_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hx0.le j) 3) hxp_pos.le
  have hle_cube : (monomialCount p n ((p - 1) * n / 3) : ℝ) ^ 3 ≤ (B ^ n) ^ 3 := by
    calc (monomialCount p n ((p - 1) * n / 3) : ℝ) ^ 3
        ≤ ((∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1)) ^ n := hcube
      _ ≤ (B ^ 3) ^ n := pow_le_pow_left₀ hratio_nonneg hratio n
      _ = (B ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm 3 n]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (pow_nonneg hB0 n) hle_cube

end ChernoffBound

section CapSetAsymptotics

lemma sum_range_three (x : ℝ) :
    ∑ j ∈ Finset.range 3, x ^ j = 1 + x + x ^ 2 := by
  simp [Finset.sum_range_succ]

/-- Sharp certified cap-set upper bound:
`A.card ≤ 3 * (2.75510462)^n` for every cap set `A ⊆ (Fin n → ZMod 3)`.
(Optimal Ellenberg–Gijswijt constant is `((1 + x* + x*^2)^3 / x*^2)^(1/3) ≈ 2.7551046130...`.) -/
theorem capset_upper_275510462 (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    (A.card : ℝ) ≤ 3 * ((275510462 : ℝ) / 100000000) ^ n := by
  have hcard : (A.card : ℝ) ≤ 3 * (monomialCount 3 n (2 * n / 3) : ℝ) := by
    exact_mod_cast capset_card_le_three_mul_monomialCount A hA
  have hmono : (monomialCount 3 n (2 * n / 3) : ℝ) ≤ ((275510462 : ℝ) / 100000000) ^ n := by
    apply monomialCount_le_base_pow 3 n (x := (59307 : ℝ) / 100000)
    · norm_num
    · norm_num
    · norm_num
    · rw [sum_range_three]; norm_num
  linarith

/-- **Theorem A (`capset_upper_2755105`)**:
For every `n : ℕ` and every cap set `A ⊆ (Fin n → ZMod 3)`,
`(A.card : ℝ) ≤ 3 * (2.755105 : ℝ) ^ n`. -/
theorem capset_upper_2755105 (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    (A.card : ℝ) ≤ 3 * ((2755105 : ℝ) / 1000000) ^ n := by
  have hcard : (A.card : ℝ) ≤ 3 * (monomialCount 3 n (2 * n / 3) : ℝ) := by
    exact_mod_cast capset_card_le_three_mul_monomialCount A hA
  have hmono : (monomialCount 3 n (2 * n / 3) : ℝ) ≤ ((2755105 : ℝ) / 1000000) ^ n := by
    apply monomialCount_le_base_pow 3 n (x := (593 : ℝ) / 1000)
    · norm_num
    · norm_num
    · norm_num
    · rw [sum_range_three]; norm_num
  linarith

/-- **Theorem B (`capset_upper_three_mul_2756`)**:
For every `n : ℕ` and every cap set `A ⊆ (Fin n → ZMod 3)`,
`(A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n`. -/
theorem capset_upper_three_mul_2756 (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    (A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n := by
  have h1 := capset_upper_2755105 n A hA
  have h2 : ((2755105 : ℝ) / 1000000) ^ n ≤ (2.756 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith

/-- Explicit threshold version of Ellenberg–Gijswijt Corollary 5:
for every `n ≥ 6157` and every cap set `A ⊆ (Fin n → ZMod 3)`, `(A.card : ℝ) ≤ (2.756 : ℝ) ^ n`. -/
theorem capset_le_2756_of_ge {n : ℕ} (hn : 6157 ≤ n)
    (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    (A.card : ℝ) ≤ (2.756 : ℝ) ^ n := by
  have h1 := capset_upper_2755105 n A hA
  set b : ℝ := (2755105 : ℝ) / 1000000
  have hb_pos : 0 < b := by norm_num [b]
  set δ : ℝ := (895 : ℝ) / 2755105
  have hratio : (2.756 : ℝ) / b = 1 + δ := by norm_num [b, δ]
  have hbern : (3 : ℝ) ≤ (1 + δ) ^ n := by
    have hge : (3 : ℝ) ≤ 1 + (n : ℝ) * δ := by
      have hn' : (6157 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (6157 : ℝ) * δ ≥ 2 := by norm_num [δ]
      nlinarith
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by norm_num [δ]) n
    linarith
  have h3le : 3 * b ^ n ≤ (2.756 : ℝ) ^ n := by
    have hbn_pos : 0 < b ^ n := pow_pos hb_pos n
    rw [← le_div_iff₀ hbn_pos, ← div_pow, hratio]
    exact hbern
  exact h1.trans h3le

/-- **Theorem C (`capset_eventually_le_2756`, Ellenberg–Gijswijt Corollary 5)**:
There exists `N₀ : ℕ` such that for every `n ≥ N₀` and every cap set `A ⊆ (Fin n → ZMod 3)`,
`(A.card : ℝ) ≤ (2.756 : ℝ) ^ n`. -/
theorem capset_eventually_le_2756 :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ A : Finset (Fin n → ZMod 3), IsCapSet A →
      (A.card : ℝ) ≤ (2.756 : ℝ) ^ n :=
  ⟨6157, fun _ hn A hA => capset_le_2756_of_ge hn A hA⟩

/-- `Filter.atTop` formulation of Ellenberg–Gijswijt Corollary 5. -/
theorem capset_eventually_le_2756_atTop :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (Fin n → ZMod 3), IsCapSet A →
      (A.card : ℝ) ≤ (2.756 : ℝ) ^ n := by
  rw [Filter.eventually_atTop]
  exact capset_eventually_le_2756

/-- Upper bound on Mathlib's verbatim `addRothNumber` of `(Fin n → ZMod 3)`. -/
theorem addRothNumber_capset_le_three_mul_2755105 (n : ℕ) :
    (addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) : ℝ) ≤
      3 * ((2755105 : ℝ) / 1000000) ^ n := by
  rcases addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod 3)) with ⟨A, _, hcard, hfree⟩
  rw [← hcard]
  exact capset_upper_2755105 n A ((isCapSet_iff_threeAPFree A).mpr hfree)

/-- **Little-o Cap-Set Bound (`addRothNumber_capset_isLittleO_2756`)**:
The maximum cap-set size in `(Fin n → ZMod 3)` satisfies `r_3(F_3^n) = o(2.756^n)` as `n → ∞`. -/
theorem addRothNumber_capset_isLittleO_2756 :
    (fun n : ℕ => (addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) : ℝ)) =o[atTop]
      (fun n : ℕ => (2.756 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set r : ℝ := ((2755105 : ℝ) / 1000000) / (2.756 : ℝ)
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have htend : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hev : ∀ᶠ n : ℕ in atTop, r ^ n < c / 3 := by
    have hmem : Set.Iio (c / 3) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by linarith)
    exact htend.eventually hmem
  filter_upwards [hev] with n hn
  have h1 := addRothNumber_capset_le_three_mul_2755105 n
  have h2756_pos : (0 : ℝ) < (2.756 : ℝ) ^ n := pow_pos (by norm_num) n
  have hnorm_lhs : ‖(addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) : ℝ)‖ =
      (addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hnorm_rhs : ‖(2.756 : ℝ) ^ n‖ = (2.756 : ℝ) ^ n :=
    Real.norm_of_nonneg h2756_pos.le
  rw [hnorm_lhs, hnorm_rhs]
  have hstep : 3 * ((2755105 : ℝ) / 1000000) ^ n ≤ c * (2.756 : ℝ) ^ n := by
    have hdiv : ((2755105 : ℝ) / 1000000) ^ n / (2.756 : ℝ) ^ n = r ^ n := by
      rw [← div_pow]
    have hlt : ((2755105 : ℝ) / 1000000) ^ n < (c / 3) * (2.756 : ℝ) ^ n := by
      rw [← div_lt_iff₀ h2756_pos, hdiv]
      exact hn
    linarith
  exact h1.trans hstep

end CapSetAsymptotics

section GeneralOddPrimeSaving

private lemma two_mul_sum_range_id (p : ℕ) :
    2 * (∑ j ∈ Finset.range p, j) = p * (p - 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_range_id_real (p : ℕ) :
    (∑ j ∈ Finset.range p, (j : ℝ)) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 := by
  have hnat := two_mul_sum_range_id p
  have hreal : (2 : ℝ) * (∑ j ∈ Finset.range p, (j : ℝ)) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hnat
    simpa [Nat.cast_mul, Nat.cast_sum] using h
  linarith

/-- Analytic existence of an exponential saving point `x ∈ (0, 1)` for every `p ≥ 2`:
`(∑ j ∈ Finset.range p, x ^ j) ^ 3 < p ^ 3 * x ^ (p - 1)`. -/
theorem exists_x_geom_cube_lt_pow {p : ℕ} (hp : 2 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      (∑ j ∈ Finset.range p, x ^ j) ^ 3 < (p : ℝ) ^ 3 * x ^ (p - 1) := by
  let S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range p, x ^ j
  let g : ℝ → ℝ := fun x => (S x) ^ 3 - (p : ℝ) ^ 3 * x ^ (p - 1)
  have hS1 : S 1 = (p : ℝ) := by simp [S]
  have hg1 : g 1 = 0 := by simp [g, hS1]
  have hS_deriv : HasDerivAt S ((p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2) 1 := by
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range p, x ^ j)
        (∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1)) 1 := by
      exact HasDerivAt.fun_sum fun j _ => hasDerivAt_pow j (1 : ℝ)
    convert hsum using 1
    simp only [one_pow, mul_one]
    exact (sum_range_id_real p).symm
  have hS3_deriv : HasDerivAt (fun x => (S x) ^ 3)
      (3 * (p : ℝ) ^ 2 * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2)) 1 := by
    have h := hS_deriv.fun_pow 3
    simpa [hS1] using h
  have hR_deriv : HasDerivAt (fun x => (p : ℝ) ^ 3 * x ^ (p - 1))
      ((p : ℝ) ^ 3 * ((p - 1 : ℕ) : ℝ)) 1 := by
    have h := (hasDerivAt_pow (p - 1) (1 : ℝ)).const_mul ((p : ℝ) ^ 3)
    simpa using h
  let d₀ : ℝ := (p : ℝ) ^ 3 * ((p - 1 : ℕ) : ℝ) / 2
  have hg_deriv : HasDerivAt g d₀ 1 := by
    have h := hS3_deriv.sub hR_deriv
    convert h using 1
    dsimp only [d₀]
    ring
  have hd₀_pos : 0 < d₀ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    dsimp only [d₀]
    positivity
  -- Extract ε-δ estimate from HasDerivAt g d₀ 1
  have ho := (hasDerivAt_iff_isLittleO.mp hg_deriv).bound (show (0 : ℝ) < d₀ / 2 by linarith)
  rw [Metric.eventually_nhds_iff] at ho
  rcases ho with ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  have hdist : dist (1 - t) (1 : ℝ) < δ := by
    rw [Real.dist_eq]
    have : |(1 - t) - 1| = t := by
      have : (1 - t) - 1 = -t := by ring
      rw [this, abs_neg, abs_of_pos ht_pos]
    linarith
  have hbound := hδ hdist
  rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hbound
  have hsub_eq : (1 - t) - 1 = -t := by ring
  rw [hsub_eq, abs_neg, abs_of_pos ht_pos] at hbound
  have hle : g (1 - t) - (-t) * d₀ ≤ d₀ / 2 * t := by
    have := (abs_le.mp hbound).2
    simpa [smul_eq_mul] using this
  have hgx_neg : g (1 - t) < 0 := by nlinarith
  dsimp only [g, S] at hgx_neg
  linarith

/-- **Theorem D (`threeAPFree_general_prime_exp_saving`)**:
For every odd prime `p` (`hp : 3 ≤ p`), there exists a real constant `c_p` with `0 < c_p < p`
such that for every dimension `n : ℕ` and every 3-AP-free subset `A : Finset (Fin n → ZMod p)`,
`(A.card : ℝ) ≤ 3 * c_p ^ n`. -/
theorem threeAPFree_general_prime_exp_saving {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ c_p : ℝ, 0 < c_p ∧ c_p < (p : ℝ) ∧
      ∀ (n : ℕ) (A : Finset (Fin n → ZMod p)), IsThreeAPFree A →
        (A.card : ℝ) ≤ 3 * c_p ^ n := by
  rcases exists_x_geom_cube_lt_pow (show 2 ≤ p by omega) with ⟨x, hx0, hx1, hstrict⟩
  have hxp_pos : 0 < x ^ (p - 1) := pow_pos hx0 (p - 1)
  have hS_pos : 0 < ∑ j ∈ Finset.range p, x ^ j := by
    have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    calc (0 : ℝ) < (1 : ℝ) := by norm_num
      _ = x ^ (0 : ℕ) := by simp
      _ ≤ ∑ j ∈ Finset.range p, x ^ j :=
          Finset.single_le_sum (fun j _ => pow_nonneg hx0.le j) h0mem
  set R : ℝ := (∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1)
  have hR_pos : 0 < R := div_pos (pow_pos hS_pos 3) hxp_pos
  set c_p : ℝ := R ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c_p := Real.rpow_pos_of_pos hR_pos _
  have hc_cube : c_p ^ 3 = R := by
    dsimp only [c_p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    norm_num
  have hc_lt_p : c_p < (p : ℝ) := by
    have hR_lt : c_p ^ 3 < (p : ℝ) ^ 3 := by
      rw [hc_cube]
      exact (div_lt_iff₀ hxp_pos).mpr hstrict
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg p) hR_lt
  refine ⟨c_p, hc_pos, hc_lt_p, ?_⟩
  intro n A hA
  have hcard : (A.card : ℝ) ≤ 3 * (monomialCount p n ((p - 1) * n / 3) : ℝ) := by
    exact_mod_cast card_le_three_mul_monomialCount hp A hA
  have hcert : (∑ j ∈ Finset.range p, x ^ j) ^ 3 ≤ c_p ^ 3 * x ^ (p - 1) := by
    rw [hc_cube]
    dsimp only [R]
    rw [div_mul_cancel₀ _ hxp_pos.ne']
  have hmono : (monomialCount p n ((p - 1) * n / 3) : ℝ) ≤ c_p ^ n :=
    monomialCount_le_base_pow p n hx0 hx1.le hc_pos.le hcert
  linarith

/-- Corollary: Mathlib's `addRothNumber (Fin n → ZMod p)` exhibits exponential saving `o(p^n)`
for every odd prime `p ≥ 3`. -/
theorem addRothNumber_general_prime_exp_saving {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ c_p : ℝ, 0 < c_p ∧ c_p < (p : ℝ) ∧
      ∀ n : ℕ, (addRothNumber (Finset.univ : Finset (Fin n → ZMod p)) : ℝ) ≤ 3 * c_p ^ n := by
  rcases threeAPFree_general_prime_exp_saving (p := p) hp with ⟨c_p, hc0, hcp, hbound⟩
  refine ⟨c_p, hc0, hcp, fun n => ?_⟩
  rcases addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod p)) with ⟨A, _, hcard, hfree⟩
  rw [← hcard]
  exact hbound n A ((isThreeAPFree_iff_threeAPFree A).mpr hfree)

end GeneralOddPrimeSaving

end EllenbergGijswijt
