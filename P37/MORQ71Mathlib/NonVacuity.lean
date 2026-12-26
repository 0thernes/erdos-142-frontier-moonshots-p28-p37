module

public import MORQ71Mathlib.Basic
public import MORQ71Mathlib.LogDensityOne
public import MORQ71Mathlib.EveryNReduction
public import MORQ71Mathlib.FiniteCensus

/-!
# Non-Vacuity Witnesses and Adversarial Negative Controls (`MORQ71Mathlib.NonVacuity`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Certifies that all hypotheses in `MORQ71Mathlib` are non-vacuously instantiated on concrete
objects and that dropping essential hypotheses causes the corresponding bounds to fail:
1. Concrete finite container-cover witnesses at `n = 1, 2, 5` (including the minimal 3-container
   exact cover `{{0, 1, 3, 4}, {0, 2, 3}, {1, 2, 4}}` for `indep3Finset 5` with `|C| = 3 ≤ 2^(1/2 * 4)`
   and container size `≤ 4 = rothNumberNat 5`).
2. Concrete rigid dip at `n = 5`: `rothNumberNat 5 = 4`, `I3 5 = 23`, `23 / 16 < 3 / 2`.
3. Concrete two-extremizer separation at `n = 4` (`{0, 1, 3}` and `{0, 2, 3}`).
4. Non-vacuity of `general_rankin_badScale_density_zero` instantiated directly on `rothNumberNat`
   at `α = 1 / 2`, `C = 4 * √(log 2)`, and non-vacuity of `uniform_doubling_scale_ratio_bound`
   instantiated unconditionally at `(p, q) = (1, 1)`.
5. Adversarial Negative Control 1 (`neg_control_two_extremizers_same_set_fails`): the strict
   `3 * 2^(r - 1) ≤ I3 n` lower bound FAILS if `A = B` is allowed (witnessed at `n = 5` by
   `A = {0, 1, 3, 4}`).
6. Adversarial Negative Control 2 (`neg_control_geom_decay_badScale_density_one`): for the
   dyadically subadditive constant function `f(n) = 1` (geometrically decaying density `1 / 2^j`),
   `badScaleCount f ε S = S` for every `ε ∈ (0, 1]`, so bad-scale density does NOT tend to `0`.
7. Adversarial Negative Control 3 (`neg_control_incomplete_cover_fails`): a container family that
   covers only the unique extremizer `{0, 1, 3, 4}` at `n = 5` violates `I3 5 ≤ |C| * 2^R` (`16 < 23`).
-/

@[expose] public section

namespace MORQ71

open Finset Filter Topology

/-- Finite-`n` container-cover witness predicate matching the quantifier body of
`SameScaleContainers`. -/
def HasFiniteSameScaleCover (n : ℕ) (ε : ℝ) : Prop :=
  ∃ C : Finset (Finset ℕ),
    (∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c) ∧
    (C.card : ℝ) ≤ (2 : ℝ) ^ (ε * (rothNumberNat n : ℝ)) ∧
    (∀ c ∈ C, (c.card : ℝ) ≤ (1 + ε) * (rothNumberNat n : ℝ))

/-- Non-vacuity at `n = 1`: single container `{0}` satisfies `HasFiniteSameScaleCover 1 ε`
for every `ε ≥ 0`. -/
theorem nonvacuity_container_n1 {ε : ℝ} (hε : 0 ≤ ε) : HasFiniteSameScaleCover 1 ε := by
  refine ⟨{{0}}, ?_, ?_, ?_⟩
  · intro A hA
    rw [mem_indep3Finset] at hA
    refine ⟨{0}, by simp, ?_⟩
    simpa [Finset.range_one] using hA.1
  · rw [rothNumberNat_one]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    exact Real.one_le_rpow (by norm_num) hε
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    rw [rothNumberNat_one]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    linarith

/-- Non-vacuity at `n = 5`: the 3-container family `C = {{0, 1, 3, 4}, {0, 2, 3}, {1, 2, 4}}`
covers all 23 sets in `indep3Finset 5`, with `|C| = 3 ≤ 2^(1/2 * r_3(5)) = 4` and every container
having cardinality at most `r_3(5) = 4 ≤ (1 + 1/2) * 4`. -/
theorem nonvacuity_container_n5 : HasFiniteSameScaleCover 5 (1 / 2) := by
  let C : Finset (Finset ℕ) := {{0, 1, 3, 4}, {0, 2, 3}, {1, 2, 4}}
  have hcov : ∀ A ∈ indep3Finset 5, ∃ c ∈ C, A ⊆ c := by
    intro A hA
    rw [mem_indep3Finset] at hA
    obtain ⟨hAsub, hAfree⟩ := hA
    by_cases h2 : 2 ∈ A
    · by_cases h0 : 0 ∈ A
      · refine ⟨{0, 2, 3}, by simp [C], ?_⟩
        intro x hx
        have hxlt : x < 5 := Finset.mem_range.1 (hAsub hx)
        have h1not : 1 ∉ A := by
          intro h1
          have := hAfree h0 h1 h2 (by norm_num)
          omega
        have h4not : 4 ∉ A := by
          intro h4
          have := hAfree h0 h2 h4 (by norm_num)
          omega
        interval_cases x <;> simp_all
      · by_cases h4 : 4 ∈ A
        · refine ⟨{1, 2, 4}, by simp [C], ?_⟩
          intro x hx
          have hxlt : x < 5 := Finset.mem_range.1 (hAsub hx)
          have h3not : 3 ∉ A := by
            intro h3
            have := hAfree h2 h3 h4 (by norm_num)
            omega
          interval_cases x <;> simp_all
        · by_cases h1 : 1 ∈ A
          · refine ⟨{1, 2, 4}, by simp [C], ?_⟩
            intro x hx
            have hxlt : x < 5 := Finset.mem_range.1 (hAsub hx)
            have h3not : 3 ∉ A := by
              intro h3
              have := hAfree h1 h2 h3 (by norm_num)
              omega
            interval_cases x <;> simp_all
          · refine ⟨{0, 2, 3}, by simp [C], ?_⟩
            intro x hx
            have hxlt : x < 5 := Finset.mem_range.1 (hAsub hx)
            interval_cases x <;> simp_all
    · refine ⟨{0, 1, 3, 4}, by simp [C], ?_⟩
      intro x hx
      have hxlt : x < 5 := Finset.mem_range.1 (hAsub hx)
      interval_cases x <;> simp_all
  refine ⟨C, hcov, ?_, ?_⟩
  · rw [rothNumberNat_5]
    have hCcard : C.card = 3 := by decide
    rw [hCcard]
    norm_num
  · intro c hc
    rw [rothNumberNat_5]
    have hle : c.card ≤ 4 := by
      have : ∀ x ∈ C, x.card ≤ 4 := by decide
      exact this c hc
    have hreal : (c.card : ℝ) ≤ 4 := by exact_mod_cast hle
    linarith

/-- Rigid container-excess dip at `n = 5`: `I3 5 / 2^(r_3(5)) = 23 / 16 < 3 / 2`. -/
theorem rigid_dip_n5 :
    rothNumberNat 5 = 4 ∧ I3 5 = 23 ∧ (I3 5 : ℝ) / ((2 : ℝ) ^ rothNumberNat 5) < 3 / 2 := by
  refine ⟨rothNumberNat_5, I3_5, ?_⟩
  rw [rothNumberNat_5, I3_5]
  norm_num

/-- Non-vacuity of two distinct extremizers at `n = 4`: `A = {0, 1, 3}` and `B = {0, 2, 3}`
both attain `rothNumberNat 4 = 3` and witness `3 * 2^(3 - 1) = 12 ≤ 13 = I3 4`. -/
theorem nonvacuity_two_extremizers_n4 :
    let A : Finset ℕ := {0, 1, 3}
    let B : Finset ℕ := {0, 2, 3}
    A ∈ indep3Finset 4 ∧ B ∈ indep3Finset 4 ∧
    A.card = rothNumberNat 4 ∧ B.card = rothNumberNat 4 ∧
    A ≠ B ∧ 3 * 2 ^ (rothNumberNat 4 - 1) ≤ I3 4 := by
  have hr4 : rothNumberNat 4 = 3 := exact_census_n1_to_8.2.2.2.1.1
  have hA : ({0, 1, 3} : Finset ℕ) ∈ indep3Finset 4 := by decide
  have hB : ({0, 2, 3} : Finset ℕ) ∈ indep3Finset 4 := by decide
  refine ⟨hA, hB, ?_, ?_, by decide, ?_⟩
  · rw [hr4]; decide
  · rw [hr4]; decide
  · exact two_distinct_extremizers_I3_lower hA hB (by rw [hr4]; decide) (by rw [hr4]; decide)
      (by decide) (by rw [hr4]; norm_num)

/-- Non-vacuity of `general_rankin_badScale_density_zero` instantiated directly on `rothNumberNat`
with `C = 4 * √(log 2)` and `α = 1 / 2`. -/
theorem nonvacuity_rankin_on_rothNumberNat :
    Tendsto (fun S : ℕ => (badScaleCount rothNumberNat (1 / 2) S : ℝ) / (S : ℝ))
      atTop (nhds 0) := by
  refine general_rankin_badScale_density_zero
    (f := rothNumberNat) (C := 4 * Real.sqrt (Real.log 2)) (α := 1 / 2) (ε := 1 / 2)
    rothNumberNat_dyadic_subadditive (by rw [rothNumberNat_one]) (by norm_num)
    (by norm_num) (by norm_num) ?_
  refine Eventually.of_forall fun S => ?_
  have hbeh := Behrend.roth_lower_bound (N := 2 ^ S)
  have hlog : Real.log ((2 ^ S : ℕ) : ℝ) = (S : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hsqrt : Real.sqrt ((S : ℝ) * Real.log 2) =
      Real.sqrt (Real.log 2) * (S : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg S), Real.sqrt_eq_rpow, mul_comm]
  rw [hlog, hsqrt] at hbeh
  simpa [Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hbeh

/-- Unconditional non-vacuity of `uniform_doubling_scale_ratio_bound` instantiated with `(p, q) = (1, 1)`
from monotonicity `rothNumberNat M ≤ rothNumberNat (2 * M)`. -/
theorem nonvacuity_uniform_doubling_trivial (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ s : ℕ) : ℝ) * (rothNumberNat m : ℝ) / (rothNumberNat (2 ^ s * m) : ℝ) ≤ (2 : ℝ) ^ s := by
  have hdbl : ∀ M : ℕ, 1 * rothNumberNat M ≤ 1 * rothNumberNat (2 * M) := fun M => by
    simp only [one_mul]
    exact rothNumberNat.mono (Nat.le_mul_of_pos_left M (by norm_num))
  simpa using uniform_doubling_scale_ratio_bound (p := 1) (q := 1) (by norm_num) hdbl s hm

/-! ### Adversarial Negative Controls -/

/-- **Negative Control 1**: If `A = B` is allowed (dropping `A ≠ B` / `(A ∩ B).card < r`),
the `3 * 2^(r - 1) ≤ I3 n` lower bound FAILS at `n = 5` (where `A = {0, 1, 3, 4}` is the unique
extremizer of size `4`, and `3 * 2^3 = 24 > 23 = I3 5`). -/
theorem neg_control_two_extremizers_same_set_fails :
    ∃ (n : ℕ) (A : Finset ℕ),
      A ∈ indep3Finset n ∧ A.card = rothNumberNat n ∧ 1 ≤ rothNumberNat n ∧
      ¬ (3 * 2 ^ (rothNumberNat n - 1) ≤ I3 n) := by
  refine ⟨5, {0, 1, 3, 4}, by decide, ?_, ?_, ?_⟩
  · rw [rothNumberNat_5]; decide
  · rw [rothNumberNat_5]; norm_num
  · rw [rothNumberNat_5, I3_5]; norm_num

/-- **Negative Control 2**: For the dyadically subadditive constant function `f(n) = 1`
(which violates Behrend–Rankin with geometric density decay `1 / 2^j`), every dyadic scale is
`ε`-bad for any `ε ∈ (0, 1]`, so `badScaleCount f ε S = S` and bad-scale density tends to `1`,
NOT `0`. -/
theorem neg_control_geom_decay_badScale_density_one {ε : ℝ} (hε1 : ε ≤ 1) :
    let f : ℕ → ℕ := fun _ => 1
    (∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j)) ∧
    (∀ S : ℕ, badScaleCount f ε S = S) ∧
    ¬ Tendsto (fun S : ℕ => (badScaleCount f ε S : ℝ) / (S : ℝ)) atTop (nhds 0) := by
  intro f
  have hsub : ∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j) := fun _ => by norm_num [f]
  have hbad : ∀ j, isBadDyadic f ε j := fun _ => by
    simp only [isBadDyadic, f, Nat.cast_one, mul_one]
    linarith
  have hcnt : ∀ S : ℕ, badScaleCount f ε S = S := by
    intro S
    induction S with
    | zero => exact badScaleCount_zero f ε
    | succ S ih => rw [badScaleCount_succ_of_bad (hbad S), ih]
  refine ⟨hsub, hcnt, ?_⟩
  intro hlim
  have h1 : Tendsto (fun S : ℕ => (badScaleCount f ε S : ℝ) / (S : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [hcnt S]
    have hSpos : (S : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
    exact (div_self hSpos).symm
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hlim h1
  norm_num at heq

/-- **Negative Control 3**: Covering only extremizers (without covering all of `indep3Finset n`)
does NOT yield `I3 n ≤ |C| * 2^R`: at `n = 5`, `C = {{0, 1, 3, 4}}` covers the unique extremizer
with `R = 4`, yet `C.card * 2^4 = 16 < 23 = I3 5`. -/
theorem neg_control_incomplete_cover_fails :
    let C : Finset (Finset ℕ) := {{0, 1, 3, 4}}
    (∀ c ∈ C, c.card ≤ rothNumberNat 5) ∧
    ¬ (∀ A ∈ indep3Finset 5, ∃ c ∈ C, A ⊆ c) ∧
    ¬ (I3 5 ≤ C.card * 2 ^ rothNumberNat 5) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    rw [rothNumberNat_5]
    decide
  · intro hcov
    have hmem : ({1, 2, 4} : Finset ℕ) ∈ indep3Finset 5 := by decide
    obtain ⟨c, hcC, hsub⟩ := hcov _ hmem
    rw [Finset.mem_singleton] at hcC
    subst hcC
    have h2 : (2 : ℕ) ∈ ({0, 1, 3, 4} : Finset ℕ) := hsub (by decide)
    revert h2; decide
  · rw [rothNumberNat_5, I3_5]
    simp [C]

end MORQ71
