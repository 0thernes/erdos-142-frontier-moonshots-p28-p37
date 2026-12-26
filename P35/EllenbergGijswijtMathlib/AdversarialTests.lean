import EllenbergGijswijtMathlib.NonVacuity
import Mathlib.Analysis.MeanInequalities

/-!
# Adversarial Tests and Negative Controls

This file certifies that none of the core hypotheses in our formalization are vacuous or
redundant:

1. `not_isCapSet_univ_fin1` and `not_isCapSet_line2`: sets containing a 3-AP fail `IsCapSet`,
   `IsThreeAPFree`, and Mathlib's `ThreeAPFree`.
2. `addRothNumber_capset_one_eq_two`: exact sharpness `r_3(F_3^1) = 2`.
3. `atg_collapsed_not_diagonal_on_3ap`: when `B = {0, 1, 2} ⊆ Finset.range 3` contains a
   nontrivial 3-AP, the ATG Lemma 4.3 restriction has a nonzero off-diagonal entry at `(0, 2, 1)`
   and is strictly NOT equal to `diagTensor B (fun _ => 1)`.
4. `sliceRank_diag_strictly_lt_when_zero_weight`: when a diagonal entry vanishes,
   `sliceRank (diagTensor A c) < A.card`, proving the nonvanishing hypothesis in Tao's
   Diagonal Lemma is essential.
5. `sliceRank_perturbation_tight`: exact tightness (`2 = 1 + 1`) of the slice-rank
   perturbation inequality `sliceRank T ≤ sliceRank (T + E) + sliceRank E`.
6. `generating_func_strictly_above_2755`: proves that the Ellenberg–Gijswijt generating-function
   objective `(1 + x + x^2)^3 / x^2` is strictly greater than `2.755^3` for all `x > 0`
   (explaining why `2.75510461...` is the true slice-rank constant and `2.755` is unreachable).
-/

namespace EllenbergGijswijt

open Finset

section CapSetNegativeControls

/-- The full space `F_3^1` contains the line `{0, 1, 2}` and fails `IsCapSet`. -/
theorem not_isCapSet_univ_fin1 :
    ¬ IsCapSet (Finset.univ : Finset (Fin 1 → ZMod 3)) := by
  intro h
  have hsum : (![0] : Fin 1 → ZMod 3) + ![1] + ![2] = 0 := by
    ext i; fin_cases i; decide
  have h01 := (h ![0] (Finset.mem_univ _) ![1] (Finset.mem_univ _) ![2] (Finset.mem_univ _) hsum).1
  have : (0 : ZMod 3) = 1 := congrFun h01 0
  revert this; decide

/-- The affine line `{(0,0), (1,1), (2,2)} ⊆ F_3^2` fails `IsCapSet`, `IsThreeAPFree`,
and Mathlib's `ThreeAPFree`. -/
def affineLine2 : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 1], ![2, 2]}

theorem not_isCapSet_affineLine2 : ¬ IsCapSet affineLine2 := by
  intro h
  have hx : (![0, 0] : Fin 2 → ZMod 3) ∈ affineLine2 := by simp [affineLine2]
  have hy : (![1, 1] : Fin 2 → ZMod 3) ∈ affineLine2 := by simp [affineLine2]
  have hz : (![2, 2] : Fin 2 → ZMod 3) ∈ affineLine2 := by simp [affineLine2]
  have hsum : (![0, 0] : Fin 2 → ZMod 3) + ![1, 1] + ![2, 2] = 0 := by
    ext i; fin_cases i <;> decide
  have h01 := (h _ hx _ hy _ hz hsum).1
  have : (0 : ZMod 3) = 1 := congrFun h01 0
  revert this; decide

theorem not_isThreeAPFree_affineLine2 : ¬ IsThreeAPFree affineLine2 := by
  rw [← isCapSet_iff_isThreeAPFree]
  exact not_isCapSet_affineLine2

theorem not_mathlib_threeAPFree_affineLine2 :
    ¬ ThreeAPFree (affineLine2 : Set (Fin 2 → ZMod 3)) := by
  rw [← isCapSet_iff_threeAPFree]
  exact not_isCapSet_affineLine2

/-- Exact cap-set maximum in dimension `n = 1`: `addRothNumber (univ : Finset (Fin 1 → ZMod 3)) = 2`. -/
theorem addRothNumber_capset_one_eq_two :
    addRothNumber (Finset.univ : Finset (Fin 1 → ZMod 3)) = 2 := by
  apply le_antisymm
  · rcases addRothNumber_spec (Finset.univ : Finset (Fin 1 → ZMod 3)) with ⟨A, _, hcard, hfree⟩
    rw [← hcard]
    have hle3 : A.card ≤ 3 := by
      calc A.card ≤ (Finset.univ : Finset (Fin 1 → ZMod 3)).card := Finset.card_le_univ A
        _ = 3 := by simp [ZMod.card]
    by_contra hgt
    have hEq3 : A.card = 3 := by omega
    have hAuniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (by simpa [ZMod.card] using hEq3)
    subst hAuniv
    exact not_isCapSet_univ_fin1 ((isCapSet_iff_threeAPFree _).mpr hfree)
  · have hfree : ThreeAPFree (capSet1 : Set (Fin 1 → ZMod 3)) :=
      (isCapSet_iff_threeAPFree capSet1).mp capSet1_isCapSet
    have hle := hfree.le_addRothNumber (Finset.subset_univ capSet1)
    rwa [capSet1_card] at hle

end CapSetNegativeControls

section ATGNegativeControls

/-- Non-3-AP-free set `B = {0, 1, 2} ⊆ Finset.range 3`. -/
def nonThreeAPSet3 : Finset ℕ := {0, 1, 2}

theorem not_isNatThreeAPFree_nonThreeAPSet3 : ¬ IsNatThreeAPFree nonThreeAPSet3 := by
  intro h
  have h0 : (0 : ℕ) ∈ nonThreeAPSet3 := by decide
  have h1 : (1 : ℕ) ∈ nonThreeAPSet3 := by decide
  have h2 : (2 : ℕ) ∈ nonThreeAPSet3 := by decide
  have := (h 0 h0 1 h1 2 h2 (by omega)).1
  omega

/-- **Adversarial Control for ATG Lemma 4.3**:
When `B = {0, 1, 2}` contains the 3-AP `(0, 1, 2)`, the collapsed restriction evaluated at
the off-diagonal entry `(0, 2, 1)` equals `1 ≠ 0`, so it is NOT equal to `diagTensor B (fun _ => 1)`. -/
theorem atg_collapsed_not_diagonal_on_3ap :
    restrictTensor (behrendCollapsedA (K := ℚ) 3 nonThreeAPSet3)
      (behrendCollapsedB (K := ℚ) 3 nonThreeAPSet3)
      (behrendCollapsedC (K := ℚ) 3 nonThreeAPSet3)
      (triangleTensor (K := ℚ) 9 9 9) ≠
      diagTensor nonThreeAPSet3 (fun _ => (1 : ℚ)) := by
  intro hEq
  have hval := congrFun (congrFun (congrFun hEq 0) 2) 1
  have hrhs : diagTensor nonThreeAPSet3 (fun _ => (1 : ℚ)) 0 2 1 = 0 := by
    unfold diagTensor; simp
  have h0B : (0 : ℕ) ∈ nonThreeAPSet3 := by decide
  have h2B : (2 : ℕ) ∈ nonThreeAPSet3 := by decide
  have h1B : (1 : ℕ) ∈ nonThreeAPSet3 := by decide
  have hfact :
      restrictTensor (behrendCollapsedA (K := ℚ) 3 nonThreeAPSet3)
        (behrendCollapsedB (K := ℚ) 3 nonThreeAPSet3)
        (behrendCollapsedC (K := ℚ) 3 nonThreeAPSet3)
        (triangleTensor (K := ℚ) 9 9 9) 0 2 1 =
      ((3 : ℕ) : ℚ)⁻¹ *
        restrictTensor (behrendSumA (K := ℚ) 3) (behrendSumB (K := ℚ) 3) (behrendSumC (K := ℚ) 3)
          (triangleTensor (K := ℚ) 9 9 9) 0 2 1 := by
    unfold restrictTensor behrendCollapsedA behrendCollapsedB behrendCollapsedC
    simp only [h0B, h2B, h1B, ↓reduceIte, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [Finset.mul_sum]
  rw [hfact, atg_behrend_3ap_indicator_restriction (K := ℚ) 3 (by omega) (by omega) (by omega),
    hrhs] at hval
  norm_num at hval

end ATGNegativeControls

section SliceRankBoundaryControls

/-- **Adversarial Control for Tao's Diagonal Lemma**:
If one weight vanishes on `A = {0, 1}`, then `sliceRank (diagTensor A c) = 1 < 2 = A.card`. -/
theorem sliceRank_diag_strictly_lt_when_zero_weight :
    let A : Finset (Fin 2) := Finset.univ
    let c : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0
    sliceRank (diagTensor A c) = 1 ∧ sliceRank (diagTensor A c) < A.card := by
  intro A c
  have hEq : diagTensor A c = diagTensor ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ)) := by
    ext x y z
    unfold diagTensor c
    by_cases h : x = y ∧ y = z ∧ x = 0
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp [A]
    · by_cases hA : x = y ∧ y = z ∧ x ∈ A
      · rcases hA with ⟨rfl, rfl, _⟩
        have hx0 : x ≠ 0 := fun hx => h ⟨rfl, rfl, hx⟩
        simp [A, hx0]
      · simp [hA, h]
  have hsr : sliceRank (diagTensor A c) = 1 := by
    rw [hEq, sliceRank_diag_eq_card ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ))
      (fun _ _ => one_ne_zero)]
    simp
  refine ⟨hsr, ?_⟩
  rw [hsr]
  decide

/-- **Tightness Control for Slice-Rank Perturbation Stability**:
With `T = D_2` (`sliceRank = 2`) and rank-1 perturbation `E = -e_{1,1,1}` (`sliceRank = 1`),
`sliceRank (T + E) = 1`, attaining exact equality `sliceRank T = sliceRank (T + E) + sliceRank E`. -/
theorem sliceRank_perturbation_tight :
    let T : Fin 2 → Fin 2 → Fin 2 → ℚ := diagTensor Finset.univ (fun _ => (1 : ℚ))
    let E : Fin 2 → Fin 2 → Fin 2 → ℚ := -diagTensor ({(1 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ))
    sliceRank T = 2 ∧ sliceRank E = 1 ∧ sliceRank (T + E) = 1 ∧
      sliceRank T = sliceRank (T + E) + sliceRank E := by
  intro T E
  have hT : sliceRank T = 2 := by
    rw [sliceRank_diag_eq_card Finset.univ (fun _ => (1 : ℚ)) (fun _ _ => one_ne_zero)]
    decide
  have hE : sliceRank E = 1 := by
    dsimp only [E]
    rw [sliceRank_neg, sliceRank_diag_eq_card ({(1 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ))
      (fun _ _ => one_ne_zero)]
    simp
  have hTE_eq : T + E = diagTensor ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ)) := by
    ext x y z
    change T x y z + E x y z = _
    dsimp only [T, E]
    change diagTensor Finset.univ (fun _ => (1 : ℚ)) x y z +
      -(diagTensor ({(1 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ)) x y z) = _
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [diagTensor]
  have hTE : sliceRank (T + E) = 1 := by
    rw [hTE_eq, sliceRank_diag_eq_card ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (1 : ℚ))
      (fun _ _ => one_ne_zero)]
    simp
  exact ⟨hT, hE, hTE, by omega⟩

/-- **Generating-Function Lower Barrier Control (`2.755 < c*`)**:
For every real `x > 0`, `(2.755 : ℝ) ^ 3 * x ^ 2 < (1 + x + x ^ 2) ^ 3`, proving that
`2.755` lies strictly below the optimal Ellenberg–Gijswijt constant `c* ≈ 2.755104613`.
Proved cleanly via 3-term weighted AM-GM with integer weights `(17, 10, 6)` (sum `33`). -/
theorem generating_func_strictly_above_2755 (x : ℝ) (hx : 0 < x) :
    (2.755 : ℝ) ^ 3 * x ^ 2 < (1 + x + x ^ 2) ^ 3 := by
  have hamgm := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (17 : ℝ) / 33) (w₂ := (10 : ℝ) / 33) (w₃ := (6 : ℝ) / 33)
    (p₁ := (1 : ℝ) / 17) (p₂ := x / 10) (p₃ := x ^ 2 / 6)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity) (by norm_num)
  have hrhs : (17 : ℝ) / 33 * ((1 : ℝ) / 17) + (10 : ℝ) / 33 * (x / 10) +
      (6 : ℝ) / 33 * (x ^ 2 / 6) = (1 + x + x ^ 2) / 33 := by ring
  rw [hrhs] at hamgm
  have hlhs_nonneg : 0 ≤ ((1 : ℝ) / 17) ^ ((17 : ℝ) / 33) * (x / 10) ^ ((10 : ℝ) / 33) *
      (x ^ 2 / 6) ^ ((6 : ℝ) / 33) := by positivity
  have hpow33 := pow_le_pow_left₀ hlhs_nonneg hamgm 33
  have ha1 : (((1 : ℝ) / 17) ^ ((17 : ℝ) / 33)) ^ (33 : ℕ) = ((1 : ℝ) / 17) ^ (17 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : ((17 : ℝ) / 33) * (33 : ℕ) = ((17 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  have ha2 : ((x / 10) ^ ((10 : ℝ) / 33)) ^ (33 : ℕ) = (x / 10) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : ((10 : ℝ) / 33) * (33 : ℕ) = ((10 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  have ha3 : ((x ^ 2 / 6) ^ ((6 : ℝ) / 33)) ^ (33 : ℕ) = (x ^ 2 / 6) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : ((6 : ℝ) / 33) * (33 : ℕ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [mul_pow, mul_pow, ha1, ha2, ha3, div_pow (1 + x + x ^ 2) 33 33] at hpow33
  have hconst : (2.755 : ℝ) ^ 33 < (33 : ℝ) ^ 33 / ((17 : ℝ) ^ 17 * (10 : ℝ) ^ 10 * (6 : ℝ) ^ 6) := by
    norm_num
  have hx22 : (0 : ℝ) < x ^ 22 := pow_pos hx 22
  have h11_lt : ((2.755 : ℝ) ^ 3 * x ^ 2) ^ 11 < ((1 + x + x ^ 2) ^ 3) ^ 11 := by
    have hmul : (33 : ℝ) ^ 33 * (((1 : ℝ) / 17) ^ 17 * (x / 10) ^ 10 * (x ^ 2 / 6) ^ 6) ≤
        (1 + x + x ^ 2) ^ 33 := by
      have h33pos : (0 : ℝ) < (33 : ℝ) ^ 33 := by positivity
      have := mul_le_mul_of_nonneg_left hpow33 h33pos.le
      rwa [mul_div_cancel₀ _ h33pos.ne'] at this
    have heq_lhs : (33 : ℝ) ^ 33 * (((1 : ℝ) / 17) ^ 17 * (x / 10) ^ 10 * (x ^ 2 / 6) ^ 6) =
        ((33 : ℝ) ^ 33 / ((17 : ℝ) ^ 17 * (10 : ℝ) ^ 10 * (6 : ℝ) ^ 6)) * x ^ 22 := by ring
    rw [heq_lhs] at hmul
    have hstrict : (2.755 : ℝ) ^ 33 * x ^ 22 <
        ((33 : ℝ) ^ 33 / ((17 : ℝ) ^ 17 * (10 : ℝ) ^ 10 * (6 : ℝ) ^ 6)) * x ^ 22 :=
      mul_lt_mul_of_pos_right hconst hx22
    have hpow_lhs : ((2.755 : ℝ) ^ 3 * x ^ 2) ^ 11 = (2.755 : ℝ) ^ 33 * x ^ 22 := by ring
    have hpow_rhs : ((1 + x + x ^ 2) ^ 3) ^ 11 = (1 + x + x ^ 2) ^ 33 := by ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 11 (by positivity) h11_lt

end SliceRankBoundaryControls

end EllenbergGijswijt
