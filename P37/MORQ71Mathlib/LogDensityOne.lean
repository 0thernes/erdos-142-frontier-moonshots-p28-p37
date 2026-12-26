module

public import MORQ71Mathlib.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative Log-Density-1 Dyadic Scale Regularity (`MORQ71Mathlib.LogDensityOne`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Combines dyadic subadditivity of Mathlib's verbatim `rothNumberNat` with Mathlib's verbatim
`Behrend.roth_lower_bound` to prove unconditionally over `ℝ`:
1. `badScale_real_product_bound`: exact multiplicative bad-scale inequality for any dyadically
   subadditive `f : ℕ → ℕ`.
2. **Headline Theorem 1 (`rothNumberNat_badScale_sqrt_bound`)**: explicit `O(√S)` upper bound
   `badScaleCount rothNumberNat ε S ≤ (4 * √(log 2) / log (2 / (2 - ε))) * √S` for every
   `ε ∈ (0, 2)` and every `S : ℕ`.
3. **Headline Theorem 2 (`rothNumberNat_badScale_density_zero`)**: quantitative `O(1 / √S)`
   dyadic log-density-1 scale regularity `badScaleCount rothNumberNat ε S / S → 0`.
4. **Headline Theorem 3 (`general_rankin_badScale_density_zero`)**: `O(S^{α - 1}) → 0`
   generalization for any `k`-AP-type dyadically subadditive function satisfying a Behrend–Rankin
   lower bound `2^S * exp(-C * S^α) ≤ f(2^S)` (`α < 1`).
5. Windowed bad-scale density-0 bounds (`rothNumberNat_badWindow_density_zero`), unconditional
   existence of arbitrarily large good dyadic windows (`exists_good_dyadic_window`), and
   unconditional divergence `rothNumberNat n → ∞` (`rothNumberNat_tendsto_atTop`).
-/

@[expose] public section

namespace MORQ71

open Finset Filter Topology

/-- A dyadic scale `j` is `ε`-bad for `f` if `f(2^(j+1)) ≤ (2 - ε) * f(2^j)`. -/
def isBadDyadic (f : ℕ → ℕ) (ε : ℝ) (j : ℕ) : Prop :=
  (f (2 ^ (j + 1)) : ℝ) ≤ (2 - ε) * (f (2 ^ j) : ℝ)

/-- Number of `ε`-bad dyadic scales `j ∈ {0, ..., S - 1}`. -/
noncomputable def badScaleCount (f : ℕ → ℕ) (ε : ℝ) (S : ℕ) : ℕ := by
  classical
  exact ((Finset.range S).filter (fun j => isBadDyadic f ε j)).card

theorem badScaleCount_zero (f : ℕ → ℕ) (ε : ℝ) : badScaleCount f ε 0 = 0 := by
  classical
  simp [badScaleCount]

theorem badScaleCount_succ_of_bad {f : ℕ → ℕ} {ε : ℝ} {S : ℕ} (h : isBadDyadic f ε S) :
    badScaleCount f ε (S + 1) = badScaleCount f ε S + 1 := by
  classical
  unfold badScaleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

theorem badScaleCount_succ_of_not_bad {f : ℕ → ℕ} {ε : ℝ} {S : ℕ} (h : ¬ isBadDyadic f ε S) :
    badScaleCount f ε (S + 1) = badScaleCount f ε S := by
  classical
  unfold badScaleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

theorem badScaleCount_le (f : ℕ → ℕ) (ε : ℝ) (S : ℕ) : badScaleCount f ε S ≤ S := by
  classical
  unfold badScaleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Exact real multiplicative bad-scale inequality for any dyadically subadditive `f : ℕ → ℕ`. -/
theorem badScale_real_product_bound {f : ℕ → ℕ}
    (hsub : ∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    {ε : ℝ} (hε2 : ε ≤ 2) (S : ℕ) :
    (f (2 ^ S) : ℝ) ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S * (f 1 : ℝ) := by
  induction S with
  | zero =>
    simp [badScaleCount_zero]
  | succ S ih =>
    by_cases hbad : isBadDyadic f ε S
    · rw [badScaleCount_succ_of_bad hbad]
      have h2e_nonneg : 0 ≤ (2 - ε : ℝ) := by linarith
      calc
        (f (2 ^ (S + 1)) : ℝ) ≤ (2 - ε) * (f (2 ^ S) : ℝ) := hbad
        _ ≤ (2 - ε) * (((2 - ε) / 2) ^ badScaleCount f ε S * (2 : ℝ) ^ S * (f 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left ih h2e_nonneg
        _ = ((2 - ε) / 2) ^ (badScaleCount f ε S + 1) * (2 : ℝ) ^ (S + 1) * (f 1 : ℝ) := by
          rw [pow_succ, pow_succ]
          ring
    · rw [badScaleCount_succ_of_not_bad hbad]
      have hstep : (f (2 ^ (S + 1)) : ℝ) ≤ 2 * (f (2 ^ S) : ℝ) := by
        exact_mod_cast hsub S
      calc
        (f (2 ^ (S + 1)) : ℝ) ≤ 2 * (f (2 ^ S) : ℝ) := hstep
        _ ≤ 2 * (((2 - ε) / 2) ^ badScaleCount f ε S * (2 : ℝ) ^ S * (f 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((2 - ε) / 2) ^ badScaleCount f ε S * (2 : ℝ) ^ (S + 1) * (f 1 : ℝ) := by
          rw [pow_succ]
          ring

private theorem log_two_div_two_sub_pos {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    0 < Real.log (2 / (2 - ε)) := by
  apply Real.log_pos
  rw [one_lt_div (by linarith : (0 : ℝ) < 2 - ε)]
  linarith

private theorem log_two_sub_div_two {ε : ℝ} (hε2 : ε < 2) :
    Real.log ((2 - ε) / 2) = -Real.log (2 / (2 - ε)) := by
  have hpos : (0 : ℝ) < 2 - ε := by linarith
  rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hpos.ne']
  ring

/-- **Headline Theorem 1 (`rothNumberNat_badScale_sqrt_bound`)**:
Combining `badScale_real_product_bound` with Mathlib's verbatim `Behrend.roth_lower_bound`,
the number of `ε`-bad dyadic scales up to `S` for Mathlib's `rothNumberNat` is unconditionally
bounded by `(4 * √(log 2) / log(2 / (2 - ε))) * √S` for every `ε ∈ (0, 2)` and every `S : ℕ`. -/
theorem rothNumberNat_badScale_sqrt_bound {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (S : ℕ) :
    (badScaleCount rothNumberNat ε S : ℝ) ≤
      (4 * Real.sqrt (Real.log 2) / Real.log (2 / (2 - ε))) * Real.sqrt (S : ℝ) := by
  have hbeh : ((2 ^ S : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log ((2 ^ S : ℕ) : ℝ))) ≤
      (rothNumberNat (2 ^ S) : ℝ) :=
    Behrend.roth_lower_bound (N := 2 ^ S)
  have hprod := badScale_real_product_bound rothNumberNat_dyadic_subadditive hε2.le S
  rw [rothNumberNat_one, Nat.cast_one, mul_one] at hprod
  have hcomb : (2 : ℝ) ^ S * Real.exp (-4 * Real.sqrt (Real.log ((2 : ℝ) ^ S))) ≤
      (2 : ℝ) ^ S * ((2 - ε) / 2) ^ (badScaleCount rothNumberNat ε S) := by
    have hbeh' : (2 : ℝ) ^ S * Real.exp (-4 * Real.sqrt (Real.log ((2 : ℝ) ^ S))) ≤
        (rothNumberNat (2 ^ S) : ℝ) := by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hbeh
    linarith [hbeh', hprod]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hexp_le : Real.exp (-4 * Real.sqrt (Real.log ((2 : ℝ) ^ S))) ≤
      ((2 - ε) / 2) ^ (badScaleCount rothNumberNat ε S) :=
    le_of_mul_le_mul_left hcomb h2pow_pos
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_pow, Real.log_pow, log_two_sub_div_two hε2] at hlog
  have hsqrt : Real.sqrt ((S : ℝ) * Real.log 2) = Real.sqrt (S : ℝ) * Real.sqrt (Real.log 2) :=
    Real.sqrt_mul (Nat.cast_nonneg S) (Real.log 2)
  rw [hsqrt] at hlog
  have hlogpos : 0 < Real.log (2 / (2 - ε)) := log_two_div_two_sub_pos hε0 hε2
  have hmul : (badScaleCount rothNumberNat ε S : ℝ) * Real.log (2 / (2 - ε)) ≤
      4 * Real.sqrt (Real.log 2) * Real.sqrt (S : ℝ) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogpos]
  exact hmul

/-- Explicit `O(1 / √S)` bad-scale density rate for `rothNumberNat`. -/
theorem rothNumberNat_badScale_density_le {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {S : ℕ} (hS : 1 ≤ S) :
    (badScaleCount rothNumberNat ε S : ℝ) / (S : ℝ) ≤
      (4 * Real.sqrt (Real.log 2) / Real.log (2 / (2 - ε))) / Real.sqrt (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (S : ℝ) := Real.sqrt_pos.2 hSpos
  have hbd := rothNumberNat_badScale_sqrt_bound hε0 hε2 S
  have hdiv : (badScaleCount rothNumberNat ε S : ℝ) / (S : ℝ) ≤
      ((4 * Real.sqrt (Real.log 2) / Real.log (2 / (2 - ε))) * Real.sqrt (S : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right hbd hSpos.le
  refine hdiv.trans_eq ?_
  field_simp [hSpos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hSpos.le]

/-- **Headline Theorem 2 (`rothNumberNat_badScale_density_zero`)**:
Unconditional quantitative dyadic log-density-1 scale regularity for Mathlib's `rothNumberNat`:
for every `ε ∈ (0, 2)`, the fraction of `ε`-bad dyadic scales tends to `0` at rate `O(1 / √S)`. -/
theorem rothNumberNat_badScale_density_zero {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    Tendsto (fun S : ℕ => (badScaleCount rothNumberNat ε S : ℝ) / (S : ℝ)) atTop (nhds 0) := by
  let C : ℝ := 4 * Real.sqrt (Real.log 2) / Real.log (2 / (2 - ε))
  have htop : Tendsto (fun S : ℕ => Real.sqrt (S : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun S : ℕ => C / Real.sqrt (S : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun S => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with S hS
    exact rothNumberNat_badScale_density_le hε0 hε2 hS

/-- General Behrend–Rankin bad-scale count bound: for any dyadically subadditive `f` with `f 1 ≤ 1`
and lower bound `2^S * exp(-C * S^α) ≤ f(2^S)`, eventually
`badScaleCount f ε S ≤ (C / log(2 / (2 - ε))) * S^α`. -/
theorem general_rankin_badScale_bound {f : ℕ → ℕ} {C α ε : ℝ}
    (hsub : ∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hf1 : f 1 ≤ 1)
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hlower : ∀ᶠ S : ℕ in atTop, (2 : ℝ) ^ S * Real.exp (-C * (S : ℝ) ^ α) ≤ (f (2 ^ S) : ℝ)) :
    ∀ᶠ S : ℕ in atTop,
      (badScaleCount f ε S : ℝ) ≤ (C / Real.log (2 / (2 - ε))) * (S : ℝ) ^ α := by
  have hlogpos : 0 < Real.log (2 / (2 - ε)) := log_two_div_two_sub_pos hε0 hε2
  filter_upwards [hlower] with S hS
  have hprod := badScale_real_product_bound hsub hε2.le S
  have hf1_real : (f 1 : ℝ) ≤ 1 := by exact_mod_cast hf1
  have h2e_nonneg : 0 ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S := by
    have : (0 : ℝ) ≤ (2 - ε) / 2 := by linarith
    positivity
  have hprod1 : (f (2 ^ S) : ℝ) ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S := by
    calc
      (f (2 ^ S) : ℝ) ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S * (f 1 : ℝ) := hprod
      _ ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S * 1 :=
        mul_le_mul_of_nonneg_left hf1_real h2e_nonneg
      _ = ((2 - ε) / 2) ^ (badScaleCount f ε S) * (2 : ℝ) ^ S := mul_one _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hcomb : (2 : ℝ) ^ S * Real.exp (-C * (S : ℝ) ^ α) ≤
      (2 : ℝ) ^ S * ((2 - ε) / 2) ^ (badScaleCount f ε S) := by
    linarith [hS, hprod1]
  have hexp_le : Real.exp (-C * (S : ℝ) ^ α) ≤ ((2 - ε) / 2) ^ (badScaleCount f ε S) :=
    le_of_mul_le_mul_left hcomb h2pow_pos
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_pow, log_two_sub_div_two hε2] at hlog
  have hmul : (badScaleCount f ε S : ℝ) * Real.log (2 / (2 - ε)) ≤ C * (S : ℝ) ^ α := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogpos]
  exact hmul

/-- Explicit `O(S^{α - 1})` rate for the Behrend–Rankin bad-scale density. -/
theorem general_rankin_badScale_rate {f : ℕ → ℕ} {C α ε : ℝ}
    (hsub : ∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hf1 : f 1 ≤ 1)
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hlower : ∀ᶠ S : ℕ in atTop, (2 : ℝ) ^ S * Real.exp (-C * (S : ℝ) ^ α) ≤ (f (2 ^ S) : ℝ)) :
    ∀ᶠ S : ℕ in atTop,
      (badScaleCount f ε S : ℝ) / (S : ℝ) ≤
        (C / Real.log (2 / (2 - ε))) * (S : ℝ) ^ (α - 1) := by
  filter_upwards [general_rankin_badScale_bound hsub hf1 hε0 hε2 hlower,
                  eventually_ge_atTop 1] with S hbd hS
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiv : (badScaleCount f ε S : ℝ) / (S : ℝ) ≤
      ((C / Real.log (2 / (2 - ε))) * (S : ℝ) ^ α) / (S : ℝ) :=
    div_le_div_of_nonneg_right hbd hSpos.le
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, Real.rpow_sub_one hSpos.ne']

/-- **Headline Theorem 3 (`general_rankin_badScale_density_zero`)**:
For any `k`-AP-type dyadically subadditive `f : ℕ → ℕ` with `f 1 ≤ 1` obeying a Behrend–Rankin
lower bound `2^S * exp(-C * S^α) ≤ f(2^S)` with `α < 1`, the bad-scale density tends to `0`
with explicit rate `O(S^{α - 1})`. -/
theorem general_rankin_badScale_density_zero {f : ℕ → ℕ} {C α ε : ℝ}
    (hsub : ∀ j, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hf1 : f 1 ≤ 1)
    (hα1 : α < 1)
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hlower : ∀ᶠ S : ℕ in atTop, (2 : ℝ) ^ S * Real.exp (-C * (S : ℝ) ^ α) ≤ (f (2 ^ S) : ℝ)) :
    Tendsto (fun S : ℕ => (badScaleCount f ε S : ℝ) / (S : ℝ)) atTop (nhds 0) := by
  have hpow : Tendsto (fun S : ℕ => (S : ℝ) ^ (α - 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using h2
  have hupper : Tendsto (fun S : ℕ => (C / Real.log (2 / (2 - ε))) * (S : ℝ) ^ (α - 1))
      atTop (nhds 0) := by
    simpa using hpow.const_mul (C / Real.log (2 / (2 - ε)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun S => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact general_rankin_badScale_rate hsub hf1 hε0 hε2 hlower

/-- A dyadic window `[a, a + s)` is `ε`-bad for `f` if it contains at least one `ε`-bad step. -/
def isBadWindow (f : ℕ → ℕ) (ε : ℝ) (s a : ℕ) : Prop :=
  ∃ t < s, isBadDyadic f ε (a + t)

/-- Count of `a ∈ {0, ..., S - 1}` whose `s`-step dyadic window `[a, a + s)` contains an `ε`-bad step. -/
noncomputable def badWindowCount (f : ℕ → ℕ) (ε : ℝ) (s S : ℕ) : ℕ := by
  classical
  exact ((Finset.range S).filter (fun a => isBadWindow f ε s a)).card

/-- Each `ε`-bad scale in `[0, S + s)` can taint at most `s` windows starting in `[0, S)`. -/
theorem badWindowCount_le_mul_badScaleCount (f : ℕ → ℕ) (ε : ℝ) (s S : ℕ) :
    badWindowCount f ε s S ≤ s * badScaleCount f ε (S + s) := by
  classical
  unfold badWindowCount badScaleCount
  let B := (Finset.range (S + s)).filter (fun j => isBadDyadic f ε j)
  have hsub : (Finset.range S).filter (fun a => isBadWindow f ε s a) ⊆
      (Finset.range s).biUnion (fun t => B.image (· - t)) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨haS, t, hts, hbad⟩ := ha
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 hts, ?_⟩
    refine Finset.mem_image.2 ⟨a + t, ?_, Nat.add_sub_cancel a t⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hbad⟩
  calc
    ((Finset.range S).filter (fun a => isBadWindow f ε s a)).card
      ≤ ((Finset.range s).biUnion (fun t => B.image (· - t))).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range s, (B.image (· - t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range s, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = s * B.card := by simp

/-- For any fixed window width `s` and threshold `ε ∈ (0, 2)`, the fraction of `ε`-bad `s`-step
dyadic windows for `rothNumberNat` tends to `0`. -/
theorem rothNumberNat_badWindow_density_zero {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (s : ℕ) :
    Tendsto (fun S : ℕ => (badWindowCount rothNumberNat ε s S : ℝ) / (S : ℝ)) atTop (nhds 0) := by
  have hshift : Tendsto (fun S : ℕ => (badScaleCount rothNumberNat ε (S + s) : ℝ) / ((S + s : ℕ) : ℝ))
      atTop (nhds 0) :=
    (rothNumberNat_badScale_density_zero hε0 hε2).comp (tendsto_add_atTop_nat s)
  have hratio : Tendsto (fun S : ℕ => ((S + s : ℕ) : ℝ) / (S : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun S : ℕ => (1 : ℝ) + (s : ℝ) / (S : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hSpos : (S : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
    push_cast
    field_simp [hSpos]
  have hupper : Tendsto (fun S : ℕ =>
      (s : ℝ) * (((badScaleCount rothNumberNat ε (S + s) : ℝ) / ((S + s : ℕ) : ℝ)) *
        (((S + s : ℕ) : ℝ) / (S : ℝ)))) atTop (nhds 0) := by
    simpa using ((hshift.mul hratio).const_mul (s : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun S => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 (by omega)
    have hSspos : (0 : ℝ) < ((S + s : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hle : (badWindowCount rothNumberNat ε s S : ℝ) ≤
        (s : ℝ) * (badScaleCount rothNumberNat ε (S + s) : ℝ) := by
      exact_mod_cast badWindowCount_le_mul_badScaleCount rothNumberNat ε s S
    have hdiv := div_le_div_of_nonneg_right hle hSpos.le
    refine hdiv.trans_eq ?_
    field_simp [hSpos.ne', hSspos.ne']

/-- Unconditional existence of arbitrarily large `ε`-good `s`-step dyadic windows for
`rothNumberNat`, extracted directly from `rothNumberNat_badWindow_density_zero`. -/
theorem exists_good_dyadic_window {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (s M : ℕ) :
    ∃ a ≥ M, ¬ isBadWindow rothNumberNat ε s a := by
  by_contra hno
  push Not at hno
  have hdens := rothNumberNat_badWindow_density_zero hε0 hε2 s
  have hge_half : ∀ᶠ S : ℕ in atTop, (1 / 2 : ℝ) ≤ (badWindowCount rothNumberNat ε s S : ℝ) / (S : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * M + 1)] with S hS
    have hsub : Finset.Ico M S ⊆ by classical exact (Finset.range S).filter (fun a => isBadWindow rothNumberNat ε s a) := by
      classical
      intro a ha
      rw [Finset.mem_Ico] at ha
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ha.2, hno a ha.1⟩
    have hcard : S - M ≤ badWindowCount rothNumberNat ε s S := by
      classical
      unfold badWindowCount
      simpa [Nat.card_Ico] using Finset.card_le_card hsub
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 (by omega)
    have hMS : (M : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show M ≤ S by omega)
    have hreal : (S : ℝ) - (M : ℝ) ≤ (badWindowCount rothNumberNat ε s S : ℝ) := by
      have h1 : ((S - M : ℕ) : ℝ) ≤ (badWindowCount rothNumberNat ε s S : ℝ) := by
        exact_mod_cast hcard
      rwa [Nat.cast_sub (show M ≤ S by omega)] at h1
    rw [le_div_iff₀ hSpos]
    have h2M : (2 * M + 1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  have hlt_half : ∀ᶠ S : ℕ in atTop, (badWindowCount rothNumberNat ε s S : ℝ) / (S : ℝ) < 1 / 2 :=
    hdens.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨S, h1, h2⟩ := (hge_half.and hlt_half).exists
  linarith

/-- On any `ε`-good `s`-step dyadic window `[a, a + s)`, `rothNumberNat` loses at most a factor
`(2 - ε) / 2` per doubling step. -/
theorem good_window_rothNumberNat_lower {ε : ℝ} (hε2 : ε < 2) {s a : ℕ}
    (hgood : ¬ isBadWindow rothNumberNat ε s a) :
    (2 - ε) ^ s * (rothNumberNat (2 ^ a) : ℝ) ≤ (rothNumberNat (2 ^ (a + s)) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hgood_prev : ¬ isBadWindow rothNumberNat ε s a := by
      rintro ⟨t, hts, htbad⟩
      exact hgood ⟨t, Nat.lt_succ_of_lt hts, htbad⟩
    have hstep_not_bad : ¬ isBadDyadic rothNumberNat ε (a + s) := by
      intro hbad
      exact hgood ⟨s, Nat.lt_succ_self s, hbad⟩
    have hstep : (2 - ε) * (rothNumberNat (2 ^ (a + s)) : ℝ) ≤
        (rothNumberNat (2 ^ (a + s + 1)) : ℝ) := by
      unfold isBadDyadic at hstep_not_bad
      linarith
    have h2e_nonneg : 0 ≤ (2 - ε : ℝ) := by linarith
    calc
      (2 - ε) ^ (s + 1) * (rothNumberNat (2 ^ a) : ℝ)
        = (2 - ε) * ((2 - ε) ^ s * (rothNumberNat (2 ^ a) : ℝ)) := by rw [pow_succ']; ring
      _ ≤ (2 - ε) * (rothNumberNat (2 ^ (a + s)) : ℝ) :=
        mul_le_mul_of_nonneg_left (ih hgood_prev) h2e_nonneg
      _ ≤ (rothNumberNat (2 ^ (a + (s + 1))) : ℝ) := by
        simpa [Nat.add_assoc] using hstep

/-- On any `ε`-good `s`-step dyadic window `[a, a + s)`, the coarse-to-fine scale ratio
`(2^s * r_3(2^a)) / r_3(2^(a+s))` is bounded above by `(2 / (2 - ε))^s`. -/
theorem good_window_scale_ratio_le {ε : ℝ} (hε2 : ε < 2) {s a : ℕ}
    (hgood : ¬ isBadWindow rothNumberNat ε s a) :
    ((2 ^ s : ℕ) : ℝ) * (rothNumberNat (2 ^ a) : ℝ) / (rothNumberNat (2 ^ (a + s)) : ℝ) ≤
      (2 / (2 - ε)) ^ s := by
  have h2e_pos : (0 : ℝ) < 2 - ε := by linarith
  have hpow_pos : (0 : ℝ) < (2 - ε) ^ s := pow_pos h2e_pos s
  have hr_pos : (0 : ℝ) < (rothNumberNat (2 ^ (a + s)) : ℝ) :=
    rothNumberNat_pos_real (Nat.one_le_pow _ _ (by norm_num))
  have hlow := good_window_rothNumberNat_lower hε2 hgood
  rw [div_le_iff₀ hr_pos, div_pow, ← mul_div_right_comm, le_div_iff₀ hpow_pos]
  push_cast
  have hmul : (2 : ℝ) ^ s * ((2 - ε) ^ s * (rothNumberNat (2 ^ a) : ℝ)) ≤
      (2 : ℝ) ^ s * (rothNumberNat (2 ^ (a + s)) : ℝ) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

/-- Unconditional divergence `rothNumberNat n → ∞` derived directly from Mathlib's
`Behrend.roth_lower_bound`. -/
theorem rothNumberNat_tendsto_atTop :
    Tendsto (fun n : ℕ => (rothNumberNat n : ℝ)) atTop atTop := by
  have hsqrt_log : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h4 : Tendsto (fun n : ℕ => (4 : ℝ) * Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    hsqrt_log.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun n : ℕ => Real.exp (4 * Real.sqrt (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp h4
  refine tendsto_atTop_mono' atTop ?_ hexp
  have hge8 : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    hsqrt_log.eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 1, hge8] with n hn h8
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
    Real.mul_self_sqrt hlog_nonneg
  have hle_exp : 4 * Real.sqrt (Real.log (n : ℝ)) ≤
      Real.log (n : ℝ) + -4 * Real.sqrt (Real.log (n : ℝ)) := by
    nlinarith [h8, hsq]
  have h1 : Real.exp (4 * Real.sqrt (Real.log (n : ℝ))) ≤
      (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) := by
    calc
      Real.exp (4 * Real.sqrt (Real.log (n : ℝ)))
        ≤ Real.exp (Real.log (n : ℝ) + -4 * Real.sqrt (Real.log (n : ℝ))) :=
          Real.exp_le_exp.2 hle_exp
      _ = (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.exp_add, Real.exp_log hnpos]
  exact h1.trans (Behrend.roth_lower_bound (N := n))

end MORQ71
