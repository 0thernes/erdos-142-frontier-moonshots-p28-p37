import QuarterWall.ObstructionA
import QuarterWall.ObstructionB
import QuarterWall.ATGBridge

/-!
# Non-Vacuity Witnesses & Adversarial Negative Controls (`QuarterWall.NonVacuity`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Certifies that none of our structures or theorems rely on vacuous hypotheses, AND constructs
explicit adversarial negative controls proving that each key hypothesis is strictly necessary:
1. Concrete non-trivial `Run 2` witnesses for `SharpStepBounds` (Route B1) and
   `SubcubicRankBounds` (Route B2).
2. Concrete `3 × 3` witness of `atg_2adic_rank_stability`: upper-triangular unimodular `M`
   perturbed by `2^4 • B` with non-zero `B`, proving `rank_{𝔽_2}(M) = 3 = rank_ℚ(M + 16 • B)`
   and explicitly verifying `det(M + 16 • B) = -1375 ≠ 0`.
3. **Adversarial Negative Control 1 (`adversarial_noneven_perturbation_drops_rank`)**:
   `M = I_2`, `E = -I_2` (`¬ (2 ∣ E 0 0)`), where `rank_{𝔽_2}(M) = 2` drops to
   `rank_ℚ(M + E) = 0`, proving the 2-divisibility hypothesis is strictly necessary.
4. **Adversarial Negative Control 2 (`adversarial_threeAP_breaks_diagonal_restriction`)**:
   For `B = {0, 1, 2}` containing the 3-AP `(0, 1, 2)`, the Salem–Spencer wire maps evaluate
   `mmTensor 9` to `1` at off-diagonal triple `((2, 0), (0, 2), (2, 1))`, proving `ThreeAPFree`
   is strictly necessary for the diagonal extraction in ATG Lemma 4.3.
5. Concrete non-vacuous `MonotoneTensorInvariant` instance (`flatteningRankInvariant`) built
   from `mmFlattening n ℚ`.
-/

namespace QuarterWall.NonVacuity

open QuarterWall.ObstructionB QuarterWall.ATGBridge

/-! ### 1. Concrete Non-Trivial Witnesses for Route B1 and Route B2 -/

/-- Explicit non-trivial 2-step run with strictly decreasing defect (`4 → 2 → 0`),
strictly increasing rank (`1 → 11 → 21`), and strictly increasing log-radius (`0 → 1 → 2`). -/
def sampleRunB1 : Run 2 where
  defect := fun i => 4 - 2 * (i : ℝ)
  gain := fun _ => 2
  rank := fun i => 1 + 10 * (i : ℝ)
  logRadius := fun i => (i : ℝ)
  terminal_defect := by norm_num
  drop := by
    intro i hi
    push_cast
    linarith

theorem witness_sharpStepBounds :
    SharpStepBounds sampleRunB1 4 2 1 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sampleRunB1]
  · simp [sampleRunB1]
  · simp [sampleRunB1]
  · intro i _; simp [sampleRunB1]
  · intro i _; simp [sampleRunB1]; norm_num; linarith
  · intro i _; simp [sampleRunB1]
  · simp [sampleRunB1]; norm_num
  · simp [sampleRunB1]; norm_num

/-- Explicit non-trivial 2-step run witnessing Route B2 (`SubcubicRankBounds`) at `L = 4, K = 2, δ = 1`. -/
def sampleRunB2 : Run 2 where
  defect := fun i => 4 - 2 * (i : ℝ)
  gain := fun _ => 2
  rank := fun i => 1 + (i : ℝ)
  logRadius := fun i => (i : ℝ)
  terminal_defect := by norm_num
  drop := by
    intro i hi
    push_cast
    linarith

theorem witness_subcubicRankBounds :
    SubcubicRankBounds sampleRunB2 4 2 1 10 := by
  have hlog : 1 < Real.log (2 + (4 : ℝ)) ∧ Real.log (2 + (4 : ℝ)) ≤ 4 :=
    one_lt_log_two_add_le_self (by norm_num : (2 : ℝ) ≤ 4)
  have hlog_pos : 0 < Real.log (2 + (4 : ℝ)) := by linarith
  have hlogsq_pos : 0 < (Real.log (2 + (4 : ℝ))) ^ 2 := sq_pos_of_pos hlog_pos
  have hlogsq_le16 : (Real.log (2 + (4 : ℝ))) ^ 2 ≤ 16 := by nlinarith
  have hlogsq_gt1 : 1 < (Real.log (2 + (4 : ℝ))) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sampleRunB2]
  · simp [sampleRunB2]
  · simp [sampleRunB2]
  · intro i _; simp [sampleRunB2]
  · intro i _
    simp only [sampleRunB2, Nat.cast_add, Nat.cast_one]
    have hstep : (1 : ℝ) ≤ (2 * 4 ^ 2 / (Real.log (2 + 4)) ^ 2) * 2 := by
      rw [show (2 * (4 : ℝ) ^ 2 / (Real.log (2 + 4)) ^ 2) * 2 = 64 / (Real.log (2 + 4)) ^ 2 by ring]
      rw [le_div_iff₀ hlogsq_pos]
      linarith
    linarith
  · intro i _
    simp only [sampleRunB2, Nat.cast_add, Nat.cast_one]
    linarith
  · simp [sampleRunB2]; norm_num
  · simp [sampleRunB2]; norm_num

/-! ### 2. Concrete `3 × 3` Witness of `atg_2adic_rank_stability` -/

def sampleM3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0;
     0, 1, 1;
     0, 0, 1]

def sampleB3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 2, 3;
     4, 5, 6;
     7, 8, 9]

/-- Explicit `3 × 3` non-vacuity witness of `atg_2adic_rank_stability` at `q = 4`:
`rank_{𝔽_2}(sampleM3) = 3 = rank_ℚ(sampleM3 + 2^4 • sampleB3)`, with explicit
determinant check `det(sampleM3 + 16 • sampleB3) = -1375 ≠ 0` (odd!). -/
theorem witness_atg_2adic_rank_stability :
    Matrix.rank (sampleM3.map (Int.castRingHom (ZMod 2))) = 3 ∧
    Matrix.rank ((sampleM3 + ((2 : ℤ) ^ 4) • sampleB3).map (Int.castRingHom ℚ)) = 3 ∧
    (sampleM3 + ((2 : ℤ) ^ 4) • sampleB3).det = -1375 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet_mod2 : (sampleM3.map (Int.castRingHom (ZMod 2))).det = 1 := by
    simp [Matrix.det_fin_three, sampleM3]
  have hrank2 : Matrix.rank (sampleM3.map (Int.castRingHom (ZMod 2))) = 3 := by
    have h := Matrix.rank_of_det_ne_zero (A := sampleM3.map (Int.castRingHom (ZMod 2)))
      (by rw [hdet_mod2]; exact one_ne_zero)
    simpa using h
  have hrank_ge : 3 ≤ Matrix.rank ((sampleM3 + ((2 : ℤ) ^ 4) • sampleB3).map (Int.castRingHom ℚ)) :=
    le_trans (le_of_eq hrank2.symm) (atg_2adic_rank_stability (by norm_num : 1 ≤ 4) sampleM3 sampleB3)
  have hrank_le : Matrix.rank ((sampleM3 + ((2 : ℤ) ^ 4) • sampleB3).map (Int.castRingHom ℚ)) ≤ 3 :=
    Matrix.rank_le_width _
  have hdet_int : (sampleM3 + ((2 : ℤ) ^ 4) • sampleB3).det = -1375 := by
    simp [Matrix.det_fin_three, sampleM3, sampleB3]
  exact ⟨hrank2, le_antisymm hrank_le hrank_ge, hdet_int⟩

/-! ### 3. Adversarial Negative Control 1: Non-Even Perturbation Destroys Rank -/

/-- **Adversarial Negative Control:** Taking `M = I_2` and `E = -I_2` violates `2 ∣ E 0 0`
and drops `rank_ℚ(M + E)` from `2` down to `0`, proving the 2-divisibility hypothesis in
`atg_2adic_rank_stability` is strictly necessary. -/
theorem adversarial_noneven_perturbation_drops_rank :
    let M : Matrix (Fin 2) (Fin 2) ℤ := 1
    let E : Matrix (Fin 2) (Fin 2) ℤ := -1
    ¬ ((2 : ℤ) ∣ E 0 0) ∧
    Matrix.rank (M.map (Int.castRingHom (ZMod 2))) = 2 ∧
    Matrix.rank ((M + E).map (Int.castRingHom ℚ)) = 0 ∧
    Matrix.rank ((M + E).map (Int.castRingHom ℚ)) <
      Matrix.rank (M.map (Int.castRingHom (ZMod 2))) := by
  intro M E
  have hnot_dvd : ¬ ((2 : ℤ) ∣ E 0 0) := by
    change ¬ ((2 : ℤ) ∣ (-1 : ℤ))
    decide
  have hM2 : M.map (Int.castRingHom (ZMod 2)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    ext i j
    by_cases h : i = j <;> simp [M, h, Matrix.one_apply]
  have hME0 : (M + E).map (Int.castRingHom ℚ) = (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    simp [M, E]
  have hr2 : Matrix.rank (M.map (Int.castRingHom (ZMod 2))) = 2 := by
    rw [hM2, Matrix.rank_one, Fintype.card_fin]
  have hr0 : Matrix.rank ((M + E).map (Int.castRingHom ℚ)) = 0 := by
    rw [hME0, Matrix.rank_zero]
  exact ⟨hnot_dvd, hr2, hr0, by omega⟩

/-! ### 4. Adversarial Negative Control 2: 3-AP Destroys Diagonal Restriction -/

/-- **Adversarial Negative Control:** The set `B = {0, 1, 2}` contains the 3-AP `0 + 2 = 1 + 1`,
and the Salem–Spencer wire maps evaluate `mmTensor 9` to `1` on the off-diagonal triple
`p₁ = (2, 0), p₂ = (0, 2), p₃ = (2, 1)` (`p₁ ≠ p₂`), proving `ThreeAPFree` is strictly
necessary in `behrend_coordinate_restriction_diagonal`. -/
theorem adversarial_threeAP_breaks_diagonal_restriction :
    let B : Finset ℕ := {0, 1, 2}
    ¬ ThreeAPFree (B : Set ℕ) ∧
    mmTensor 9 (⟨2, by omega⟩, ⟨2 + 0, by omega⟩)
               (⟨0 + 2, by omega⟩, ⟨0 + 2 * 2, by omega⟩)
               (⟨2 + 2 * 1, by omega⟩, ⟨2, by omega⟩) = 1 ∧
    ((2, 0) : ℕ × ℕ) ≠ (0, 2) := by
  intro B
  refine ⟨?_, ?_, ?_⟩
  · intro hap
    have h0 : (0 : ℕ) ∈ (B : Set ℕ) := by simp [B]
    have h1 : (1 : ℕ) ∈ (B : Set ℕ) := by simp [B]
    have h2 : (2 : ℕ) ∈ (B : Set ℕ) := by simp [B]
    have h01 : (0 : ℕ) = 1 := hap h0 h1 h2 (by norm_num)
    omega
  · unfold mmTensor
    decide
  · decide

/-! ### 5. Concrete Non-Vacuous `MonotoneTensorInvariant` Instance -/

/-- Concrete `MonotoneTensorInvariant` given by bipartite flattening rank over `ℚ`:
`valDiag r = r`, `valMM n = (mmFlattening n ℚ).rank = n^2`. -/
noncomputable def flatteningRankInvariant : MonotoneTensorInvariant where
  valDiag := fun r => (r : ℝ)
  valMM := fun n => ((mmFlattening n ℚ).rank : ℝ)
  diag_eq := fun _ => rfl
  mono_lemma43 := by
    intro n
    rw [mm_flattening_rank_eq_sq n ℚ]
    have h1 : n / 3 ≤ n := Nat.div_le_self n 3
    have h2 : rothNumberNat (n / 3) ≤ n / 3 := rothNumberNat_le (n / 3)
    have h3 : (n / 3) * rothNumberNat (n / 3) ≤ n ^ 2 := by
      calc (n / 3) * rothNumberNat (n / 3)
          ≤ n * n := Nat.mul_le_mul h1 (h2.trans h1)
        _ = n ^ 2 := (pow_two n).symm
    exact_mod_cast h3

/-- Certifies `flatteningRankInvariant` triggers both the scaling barrier (`ω = 2`) and the
flattening-dominance impossibility theorem. -/
theorem witness_flatteningRankInvariant_barrier :
    (∀ n : ℕ, flatteningRankInvariant.valMM n = (n : ℝ) ^ 2) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        flatteningRankInvariant.valMM n ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (1 / 4 : ℝ))) := by
  have hdom : ∀ n : ℕ, ((mmFlattening n ℚ).rank : ℝ) ≤ flatteningRankInvariant.valMM n :=
    fun _ => le_rfl
  refine ⟨fun n => ?_, (atg_flattening_dominating_invariant_blocked flatteningRankInvariant hdom).2⟩
  simp [flatteningRankInvariant, mm_flattening_rank_eq_sq]

end QuarterWall.NonVacuity
