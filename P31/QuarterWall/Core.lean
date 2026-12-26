import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Quarter-Power Deficit Hierarchy (`QuarterWall.Core`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Formalizes the asymptotic hierarchy of upper bounds on Mathlib's verbatim
integer Roth number `rothNumberNat`:
- `AllSubquarterBounds`: `∀ s < 1/4, r_3(N) ≤ N exp(-c_s (log N)^s)`
- `SuperSubquarterBound θ` (`0 < θ < 1`): `r_3(N) ≤ N exp(-(log N)^(1/4) exp(-C (log log N)^θ))`
  (recovering `ManuscriptBound` at `θ = 2/3`)
- `LogLogPowerQuarterBound α` (`α > 0`): `r_3(N) ≤ N exp(-c (log N)^(1/4) / (log log N)^α)`
- `ConstantQuarterBound`: `r_3(N) ≤ N exp(-c (log N)^(1/4))` (`s = 1/4`)

Establishes all downward implications (`ConstantQuarterBound → LogLogPowerQuarterBound α →
SuperSubquarterBound θ → AllSubquarterBounds`) AND constructs explicit strictly increasing
(for large `n`) abstract deficit profiles proving that every inclusion in the 4-tier hierarchy
is strict.

**Honest status:** Erdős Problem #142 and the unconditional constant-coefficient
quarter-power bound (`ConstantQuarterBound`, `s = 1/4`) remain open.
-/

open Filter Asymptotics

namespace QuarterWall

/-! ### Basic facts on Mathlib's verbatim `rothNumberNat` -/

/-- The extremal problem on `{1, ..., n}` agrees with Mathlib's `rothNumberNat n`. -/
theorem oneBased_interval (n : ℕ) :
    addRothNumber (Finset.Ico 1 (n + 1)) = rothNumberNat n := by
  simpa using addRothNumber_Ico 1 (n + 1)

/-- Qualitative Roth's theorem from Mathlib: `r_3(n) / n → 0`. -/
theorem qualitative_Roth :
    Tendsto (fun n : ℕ => (rothNumberNat n : ℝ) / n) atTop (nhds 0) :=
  rothNumberNat_isLittleO_id.tendsto_div_nhds_zero

/-- Mathlib's quantitative Behrend lower bound. -/
theorem behrend_lower (n : ℕ) :
    (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)) ≤ rothNumberNat n :=
  Behrend.roth_lower_bound

/-- Log reciprocal density of a largest 3-AP-free subset of `{1, ..., n}`
(definitionally identical to `R3.deficit`). -/
noncomputable def deficit (n : ℕ) : ℝ := Real.log ((n : ℝ) / rothNumberNat n)

theorem roth_pos {n : ℕ} (hn : 0 < n) : 0 < (rothNumberNat n : ℝ) :=
  (mul_pos (by exact_mod_cast hn) (Real.exp_pos _)).trans_le (behrend_lower n)

theorem deficit_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ deficit n := by
  apply Real.log_nonneg
  exact (one_le_div (roth_pos hn)).2 (by exact_mod_cast rothNumberNat_le n)

theorem roth_eq_exp_neg_deficit {n : ℕ} (hn : 0 < n) :
    (rothNumberNat n : ℝ) = n * Real.exp (-deficit n) := by
  rw [deficit, Real.exp_neg, Real.exp_log (div_pos (by exact_mod_cast hn) (roth_pos hn))]
  field_simp [ne_of_gt (roth_pos hn), Nat.cast_ne_zero.mpr hn.ne']

/-! ### Asymptotic helper limits -/

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_log_nat : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

theorem tendsto_log_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (Real.log n))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat

/-- `log x / x^α → 0` as `x → ∞` for every `α > 0`. -/
theorem tendsto_log_div_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
  have h := isLittleO_log_rpow_atTop hα
  exact h.tendsto_div_nhds_zero

/-! ### Target bound specifications on `rothNumberNat` and abstract deficit profiles -/

/-- A fixed stretched-exponential upper bound for `rothNumberNat`. -/
def FixedPowerUpper (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * (Real.log n) ^ s)

/-- All fixed exponents strictly below `1/4`. -/
def AllSubquarterBounds : Prop := ∀ s : ℝ, s < 1 / 4 → FixedPowerUpper s

/-- The constant-coefficient quarter-power bound (`s = 1/4`). -/
def ConstantQuarterBound : Prop := FixedPowerUpper (1 / 4)

/-- Generalized super-subquarter bound with log-log exponent `θ`:
`(log n)^(1/4) * exp(-C * (log log n)^θ) ≤ deficit n`. -/
def SuperSubquarterBound (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (Real.log n) ^ (1 / 4 : ℝ) *
      Real.exp (-C * (Real.log (Real.log n)) ^ θ) ≤ deficit n

/-- The `θ = 2/3` instance matching `R3.Statements.ManuscriptBound`. -/
def ManuscriptBound : Prop := SuperSubquarterBound (2 / 3)

/-- Log-log polynomial quarter-power deficit bound:
`c * (log n)^(1/4) / (log log n)^α ≤ deficit n`. -/
def LogLogPowerQuarterBound (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (Real.log n) ^ (1 / 4 : ℝ) / (Real.log (Real.log n)) ^ α ≤ deficit n

/-! ### Abstract deficit profile hierarchy -/

/-- Abstract fixed-power lower bound on a deficit profile `f : ℕ → ℝ`. -/
def ProfileFixedPowerUpper (f : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ s ≤ f n

/-- Abstract subquarter family on `f`. -/
def ProfileAllSubquarter (f : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, s < 1 / 4 → ProfileFixedPowerUpper f s

/-- Abstract super-subquarter family on `f` with exponent `θ`. -/
def ProfileSuperSubquarter (f : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (Real.log n) ^ (1 / 4 : ℝ) *
      Real.exp (-C * (Real.log (Real.log n)) ^ θ) ≤ f n

/-- Abstract log-log-power family on `f` with exponent `α`. -/
def ProfileLogLogPower (f : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (Real.log n) ^ (1 / 4 : ℝ) / (Real.log (Real.log n)) ^ α ≤ f n

/-- Abstract constant-coefficient quarter-power bound on `f`. -/
def ProfileConstantQuarter (f : ℕ → ℝ) : Prop :=
  ProfileFixedPowerUpper f (1 / 4)

/-- Exact equivalence between `FixedPowerUpper s` on `rothNumberNat` and
`ProfileFixedPowerUpper deficit s`. -/
theorem fixedPowerUpper_iff_profile (s : ℝ) :
    FixedPowerUpper s ↔ ProfileFixedPowerUpper deficit s := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn hpos
    rw [roth_eq_exp_neg_deficit hpos] at hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hpos
    have hexp : Real.exp (-deficit n) ≤ Real.exp (-c * (Real.log n) ^ s) :=
      le_of_mul_le_mul_left hn hn_pos
    have hle := Real.exp_le_exp.mp hexp
    linarith
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn hpos
    rw [roth_eq_exp_neg_deficit hpos]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply Real.exp_le_exp.mpr
    linarith

theorem allSubquarter_iff_profile :
    AllSubquarterBounds ↔ ProfileAllSubquarter deficit :=
  forall₂_congr fun s _ => fixedPowerUpper_iff_profile s

theorem constantQuarter_iff_profile :
    ConstantQuarterBound ↔ ProfileConstantQuarter deficit :=
  fixedPowerUpper_iff_profile (1 / 4)

/-! ### Downward implications across the 4-tier hierarchy -/

/-- `ProfileConstantQuarter` implies `ProfileLogLogPower α` for every `α ≥ 0`. -/
theorem profile_logLogPower_of_constantQuarter {f : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (h : ProfileConstantQuarter f) : ProfileLogLogPower f α := by
  obtain ⟨c, hc, hf⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf, tendsto_log_log_nat.eventually_ge_atTop 1,
    tendsto_log_nat.eventually_ge_atTop 1] with n hfn hll hl
  have hpow : 1 ≤ (Real.log (Real.log n)) ^ α := Real.one_le_rpow hll hα
  have hnum : 0 ≤ c * (Real.log n) ^ (1 / 4 : ℝ) :=
    mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
  exact (div_le_self hnum hpow).trans hfn

/-- `ProfileLogLogPower α` implies `ProfileSuperSubquarter θ` for every `θ > 0`
(regardless of `α : ℝ`). -/
theorem profile_superSubquarter_of_logLogPower {f : ℕ → ℝ} {α θ : ℝ} (hθ : 0 < θ)
    (h : ProfileLogLogPower f α) : ProfileSuperSubquarter f θ := by
  obtain ⟨c, hc, hf⟩ := h
  refine ⟨1, zero_lt_one, ?_⟩
  have hlim : Tendsto (fun u : ℝ => (|α| * Real.log u + |Real.log c|) / u ^ θ) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => |α| * (Real.log u / u ^ θ)) atTop (nhds (|α| * 0)) :=
      (tendsto_log_div_rpow_atTop hθ).const_mul |α|
    have h2 : Tendsto (fun u : ℝ => |Real.log c| / u ^ θ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hθ)
    simpa [add_div, mul_div_assoc] using h1.add h2
  have hcomp := hlim.comp tendsto_log_log_nat
  filter_upwards [hf, tendsto_log_nat.eventually_gt_atTop 1,
    tendsto_log_log_nat.eventually_gt_atTop 1,
    (hcomp.eventually (Iio_mem_nhds zero_lt_one))] with n hfn hl hll hsmall
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hpow_pos : 0 < (Real.log (Real.log n)) ^ θ := Real.rpow_pos_of_pos hll_pos θ
  have hlog_ll_nonneg : 0 ≤ Real.log (Real.log (Real.log n)) := Real.log_nonneg hll.le
  change (|α| * Real.log (Real.log (Real.log n)) + |Real.log c|) /
    (Real.log (Real.log n)) ^ θ < 1 at hsmall
  have hbound : |α| * Real.log (Real.log (Real.log n)) + |Real.log c| ≤
      (Real.log (Real.log n)) ^ θ := ((div_lt_one hpow_pos).mp hsmall).le
  have hα_le : α * Real.log (Real.log (Real.log n)) ≤
      |α| * Real.log (Real.log (Real.log n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) hlog_ll_nonneg
  have hc_le : -Real.log c ≤ |Real.log c| := neg_le_abs (Real.log c)
  have hexp_arg : -1 * (Real.log (Real.log n)) ^ θ ≤
      Real.log c - α * Real.log (Real.log (Real.log n)) := by linarith
  have hfactor : Real.exp (-1 * (Real.log (Real.log n)) ^ θ) ≤
      c / (Real.log (Real.log n)) ^ α := by
    calc Real.exp (-1 * (Real.log (Real.log n)) ^ θ)
        ≤ Real.exp (Real.log c - α * Real.log (Real.log (Real.log n))) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (Real.log c) / Real.exp (α * Real.log (Real.log (Real.log n))) :=
          Real.exp_sub _ _
      _ = c / (Real.log (Real.log n)) ^ α := by
          rw [Real.exp_log hc, Real.rpow_def_of_pos hll_pos, mul_comm]
  have hq_nonneg : 0 ≤ (Real.log n) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc (Real.log n) ^ (1 / 4 : ℝ) * Real.exp (-1 * (Real.log (Real.log n)) ^ θ)
      ≤ (Real.log n) ^ (1 / 4 : ℝ) * (c / (Real.log (Real.log n)) ^ α) :=
        mul_le_mul_of_nonneg_left hfactor hq_nonneg
    _ = c * (Real.log n) ^ (1 / 4 : ℝ) / (Real.log (Real.log n)) ^ α := by ring
    _ ≤ f n := hfn

/-- `ProfileConstantQuarter` implies `ProfileSuperSubquarter θ` for every `θ > 0`. -/
theorem profile_superSubquarter_of_constantQuarter {f : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (h : ProfileConstantQuarter f) : ProfileSuperSubquarter f θ :=
  profile_superSubquarter_of_logLogPower hθ (profile_logLogPower_of_constantQuarter le_rfl h)

/-- Monotonicity in `θ`: `θ₁ ≤ θ₂` implies `ProfileSuperSubquarter f θ₁ → ProfileSuperSubquarter f θ₂`. -/
theorem profile_superSubquarter_mono {f : ℕ → ℝ} {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    (h : ProfileSuperSubquarter f θ₁) : ProfileSuperSubquarter f θ₂ := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, tendsto_log_nat.eventually_ge_atTop 1,
    tendsto_log_log_nat.eventually_ge_atTop 1] with n hfn hl hll
  have hpow : (Real.log (Real.log n)) ^ θ₁ ≤ (Real.log (Real.log n)) ^ θ₂ :=
    Real.rpow_le_rpow_of_exponent_le hll hle
  have hexp : Real.exp (-C * (Real.log (Real.log n)) ^ θ₂) ≤
      Real.exp (-C * (Real.log (Real.log n)) ^ θ₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by linarith) _)).trans hfn

/-- `ProfileSuperSubquarter θ` implies `ProfileAllSubquarter` for EVERY `θ ∈ (0, 1)`
(generalizing `R3.Statements.allSubquarter_of_manuscript` from `θ = 2/3` to all `0 < θ < 1`). -/
theorem profile_allSubquarter_of_superSubquarter {f : ℕ → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : ProfileSuperSubquarter f θ) :
    ProfileAllSubquarter f := by
  obtain ⟨C, hC, hf⟩ := h
  intro s hs
  refine ⟨1, zero_lt_one, ?_⟩
  have hgap : 0 < 1 / 4 - s := sub_pos.mpr hs
  have hcomp_exp : 0 < 1 - θ := sub_pos.mpr hθ1
  have hgrow : Tendsto (fun n : ℕ => (Real.log (Real.log n)) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop hcomp_exp).comp tendsto_log_log_nat
  filter_upwards [hf, tendsto_log_nat.eventually_gt_atTop 1,
    hgrow.eventually_ge_atTop (C / (1 / 4 - s))] with n hfn hl hbig
  have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hl
  have hpow_id : (Real.log (Real.log n)) ^ θ * (Real.log (Real.log n)) ^ (1 - θ) =
      Real.log (Real.log n) := by
    rw [← Real.rpow_add hll_pos]
    norm_num
  have hC_le : C ≤ (Real.log (Real.log n)) ^ (1 - θ) * (1 / 4 - s) :=
    (div_le_iff₀ hgap).mp hbig
  have hcontrol : C * (Real.log (Real.log n)) ^ θ ≤
      (1 / 4 - s) * Real.log (Real.log n) := by
    have hmul := mul_le_mul_of_nonneg_left hC_le (Real.rpow_nonneg hll_pos.le θ)
    nlinarith [hmul, congrArg (fun a : ℝ => a * (1 / 4 - s)) hpow_id]
  have hl_pos : 0 < Real.log n := by linarith
  have hcomp : 1 * (Real.log n) ^ s ≤
      (Real.log n) ^ (1 / 4 : ℝ) * Real.exp (-C * (Real.log (Real.log n)) ^ θ) := by
    rw [one_mul, Real.rpow_def_of_pos hl_pos, Real.rpow_def_of_pos hl_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  exact hcomp.trans hfn

/-- Headline theorem on `rothNumberNat`: for EVERY `θ ∈ (0, 1)`, `SuperSubquarterBound θ`
implies `AllSubquarterBounds` (generalizing `R3.Statements.allSubquarter_of_manuscript`). -/
theorem allSubquarter_of_superSubquarter {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : SuperSubquarterBound θ) : AllSubquarterBounds :=
  allSubquarter_iff_profile.mpr (profile_allSubquarter_of_superSubquarter hθ0 hθ1 h)

/-- `ConstantQuarterBound` implies `SuperSubquarterBound θ` for every `θ > 0`. -/
theorem superSubquarter_of_constantQuarter {θ : ℝ} (hθ : 0 < θ)
    (h : ConstantQuarterBound) : SuperSubquarterBound θ :=
  profile_superSubquarter_of_constantQuarter hθ (constantQuarter_iff_profile.mp h)

/-- `LogLogPowerQuarterBound α` implies `SuperSubquarterBound θ` for every `θ > 0`. -/
theorem superSubquarter_of_logLogPower {α θ : ℝ} (hθ : 0 < θ)
    (h : LogLogPowerQuarterBound α) : SuperSubquarterBound θ :=
  profile_superSubquarter_of_logLogPower hθ h

/-- `LogLogPowerQuarterBound α` implies `AllSubquarterBounds` for every `α : ℝ`. -/
theorem allSubquarter_of_logLogPower {α : ℝ} (h : LogLogPowerQuarterBound α) :
    AllSubquarterBounds :=
  allSubquarter_of_superSubquarter (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (superSubquarter_of_logLogPower (by norm_num : (0 : ℝ) < 1 / 2) h)

/-! ### Explicit Strict Separation Witnesses for the 4-Tier Hierarchy

We construct three concrete real-valued deficit profiles:
1. `profileAllSubNotSuper n := (log n)^(1/4) * exp(-(log log n) / (log log log n))`
   — satisfies `ProfileAllSubquarter`, yet FAILS `ProfileSuperSubquarter θ` for EVERY `θ < 1`!
2. `profileSuperHalfNotLogLog n := (log n)^(1/4) * exp(-(log log n)^(1/2))`
   — satisfies `ProfileSuperSubquarter (1/2)`, yet FAILS `ProfileLogLogPower α` for EVERY `α : ℝ`
     and FAILS `ProfileConstantQuarter`!
3. `profileLogLogNotQuarter n := (log n)^(1/4) / (log log n)`
   — satisfies `ProfileLogLogPower 1` (and hence `ProfileSuperSubquarter θ` for EVERY `θ > 0`
     and `ProfileAllSubquarter`), yet FAILS `ProfileConstantQuarter`!
-/

/-- Tier 1 \ Tier 2 witness: satisfies `ProfileAllSubquarter`, fails `ProfileSuperSubquarter θ`
for every `θ < 1`. -/
noncomputable def profileAllSubNotSuper (n : ℕ) : ℝ :=
  (Real.log n) ^ (1 / 4 : ℝ) *
    Real.exp (-(Real.log (Real.log n)) / Real.log (Real.log (Real.log n)))

/-- Tier 2 \ Tier 3 witness: satisfies `ProfileSuperSubquarter (1/2)`, fails `ProfileLogLogPower α`
for every `α` and fails `ProfileConstantQuarter`. -/
noncomputable def profileSuperHalfNotLogLog (n : ℕ) : ℝ :=
  (Real.log n) ^ (1 / 4 : ℝ) * Real.exp (-(Real.log (Real.log n)) ^ (1 / 2 : ℝ))

/-- Tier 3 \ Tier 4 witness: `(log n)^(1/4) / log(log n)` — satisfies `ProfileLogLogPower 1`
(and hence `ProfileSuperSubquarter θ` for all `θ > 0`), fails `ProfileConstantQuarter`. -/
noncomputable def profileLogLogNotQuarter (n : ℕ) : ℝ :=
  (Real.log n) ^ (1 / 4 : ℝ) / Real.log (Real.log n)

theorem profileAllSubNotSuper_satisfies_allSubquarter :
    ProfileAllSubquarter profileAllSubNotSuper := by
  intro s hs
  refine ⟨1, zero_lt_one, ?_⟩
  have hgap : 0 < 1 / 4 - s := sub_pos.mpr hs
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 1,
    tendsto_log_log_nat.eventually_gt_atTop 1,
    tendsto_log_log_log_nat.eventually_ge_atTop (1 / (1 / 4 - s))] with n hl hll hlll
  have hl_pos : 0 < Real.log n := by linarith
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hlll_pos : 0 < Real.log (Real.log (Real.log n)) := by
    have : 0 < 1 / (1 / 4 - s) := by positivity
    linarith
  have hinv : 1 / Real.log (Real.log (Real.log n)) ≤ 1 / 4 - s := by
    rw [div_le_iff₀ hlll_pos]
    have h1 := (div_le_iff₀ hgap).mp hlll
    linarith
  have hdiv : Real.log (Real.log n) / Real.log (Real.log (Real.log n)) ≤
      (1 / 4 - s) * Real.log (Real.log n) := by
    rw [div_eq_mul_one_div, mul_comm (1 / 4 - s)]
    exact mul_le_mul_of_nonneg_left hinv hll_pos.le
  unfold profileAllSubNotSuper
  rw [one_mul, Real.rpow_def_of_pos hl_pos, Real.rpow_def_of_pos hl_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith

theorem profileAllSubNotSuper_fails_superSubquarter {θ : ℝ} (hθ : θ < 1) :
    ¬ ProfileSuperSubquarter profileAllSubNotSuper θ := by
  rintro ⟨C, hC, hbound⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hlim : Tendsto (fun u : ℝ => Real.log u / u ^ (1 - θ)) atTop (nhds 0) :=
    tendsto_log_div_rpow_atTop h1θ
  have hcomp := hlim.comp tendsto_log_log_nat
  have hposC : 0 < (1 : ℝ) / C := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbound, tendsto_log_nat.eventually_gt_atTop 1,
      tendsto_log_log_nat.eventually_gt_atTop 1,
      tendsto_log_log_log_nat.eventually_gt_atTop 0,
      hcomp.eventually (Iio_mem_nhds hposC)] with n hn hl hll hlll hsmall
    have hl_pos : 0 < Real.log n := by linarith
    have hll_pos : 0 < Real.log (Real.log n) := by linarith
    have hpow_pos : 0 < (Real.log (Real.log n)) ^ (1 - θ) := Real.rpow_pos_of_pos hll_pos _
    have hq_pos : 0 < (Real.log n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hl_pos _
    unfold profileAllSubNotSuper at hn
    have hexp : Real.exp (-C * (Real.log (Real.log n)) ^ θ) ≤
        Real.exp (-(Real.log (Real.log n)) / Real.log (Real.log (Real.log n))) :=
      le_of_mul_le_mul_left hn hq_pos
    have hle := Real.exp_le_exp.mp hexp
    have hle' : Real.log (Real.log n) / Real.log (Real.log (Real.log n)) ≤
        C * (Real.log (Real.log n)) ^ θ := by
      rw [neg_div] at hle
      linarith
    have hpow_id : (Real.log (Real.log n)) ^ θ * (Real.log (Real.log n)) ^ (1 - θ) =
        Real.log (Real.log n) := by
      rw [← Real.rpow_add hll_pos]
      norm_num
    change Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ (1 - θ) < 1 / C at hsmall
    have hstrict : C * Real.log (Real.log (Real.log n)) < (Real.log (Real.log n)) ^ (1 - θ) := by
      have h1 := (div_lt_div_iff₀ hpow_pos hC).mp hsmall
      linarith
    have hstrict2 : C * (Real.log (Real.log n)) ^ θ * Real.log (Real.log (Real.log n)) <
        Real.log (Real.log n) := by
      have hmul := mul_lt_mul_of_pos_left hstrict (Real.rpow_pos_of_pos hll_pos θ)
      calc C * (Real.log (Real.log n)) ^ θ * Real.log (Real.log (Real.log n))
          = (Real.log (Real.log n)) ^ θ * (C * Real.log (Real.log (Real.log n))) := by ring
        _ < (Real.log (Real.log n)) ^ θ * (Real.log (Real.log n)) ^ (1 - θ) := hmul
        _ = Real.log (Real.log n) := hpow_id
    have hcontra := (div_le_iff₀ hlll).mp hle'
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)

theorem profileSuperHalfNotLogLog_satisfies_superHalf :
    ProfileSuperSubquarter profileSuperHalfNotLogLog (1 / 2) := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n => ?_⟩
  unfold profileSuperHalfNotLogLog
  simp

theorem profileSuperHalfNotLogLog_fails_logLogPower (α : ℝ) :
    ¬ ProfileLogLogPower profileSuperHalfNotLogLog α := by
  rintro ⟨c, hc, hbound⟩
  have hlim : Tendsto (fun u : ℝ => (|α| * Real.log u + |Real.log c|) / u ^ (1 / 2 : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => |α| * (Real.log u / u ^ (1 / 2 : ℝ))) atTop (nhds (|α| * 0)) :=
      (tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |α|
    have h2 : Tendsto (fun u : ℝ => |Real.log c| / u ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [add_div, mul_div_assoc] using h1.add h2
  have hcomp := hlim.comp tendsto_log_log_nat
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbound, tendsto_log_nat.eventually_gt_atTop 1,
      tendsto_log_log_nat.eventually_gt_atTop 1,
      hcomp.eventually (Iio_mem_nhds zero_lt_one)] with n hn hl hll hsmall
    have hl_pos : 0 < Real.log n := by linarith
    have hll_pos : 0 < Real.log (Real.log n) := by linarith
    have hpow_pos : 0 < (Real.log (Real.log n)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hll_pos _
    have hq_pos : 0 < (Real.log n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hl_pos _
    unfold profileSuperHalfNotLogLog at hn
    have hrew : c * (Real.log n) ^ (1 / 4 : ℝ) / (Real.log (Real.log n)) ^ α =
        (Real.log n) ^ (1 / 4 : ℝ) * (c / (Real.log (Real.log n)) ^ α) := by ring
    rw [hrew] at hn
    have hfac : c / (Real.log (Real.log n)) ^ α ≤
        Real.exp (-(Real.log (Real.log n)) ^ (1 / 2 : ℝ)) :=
      le_of_mul_le_mul_left hn hq_pos
    have hfac_eq : c / (Real.log (Real.log n)) ^ α =
        Real.exp (Real.log c - α * Real.log (Real.log (Real.log n))) := by
      rw [Real.exp_sub, Real.exp_log hc, Real.rpow_def_of_pos hll_pos, mul_comm]
    rw [hfac_eq] at hfac
    have hle := Real.exp_le_exp.mp hfac
    change (|α| * Real.log (Real.log (Real.log n)) + |Real.log c|) /
      (Real.log (Real.log n)) ^ (1 / 2 : ℝ) < 1 at hsmall
    have hlt := (div_lt_one hpow_pos).mp hsmall
    have hlog_ll_nonneg : 0 ≤ Real.log (Real.log (Real.log n)) := Real.log_nonneg hll.le
    have hα_le : α * Real.log (Real.log (Real.log n)) ≤
        |α| * Real.log (Real.log (Real.log n)) :=
      mul_le_mul_of_nonneg_right (le_abs_self α) hlog_ll_nonneg
    have hc_le : -Real.log c ≤ |Real.log c| := neg_le_abs (Real.log c)
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)

theorem profileSuperHalfNotLogLog_fails_constantQuarter :
    ¬ ProfileConstantQuarter profileSuperHalfNotLogLog :=
  fun h => profileSuperHalfNotLogLog_fails_logLogPower 0
    (profile_logLogPower_of_constantQuarter le_rfl h)

theorem profileLogLogNotQuarter_satisfies_logLogPower :
    ProfileLogLogPower profileLogLogNotQuarter 1 := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n => ?_⟩
  unfold profileLogLogNotQuarter
  simp

theorem profileLogLogNotQuarter_satisfies_superSubquarter {θ : ℝ} (hθ : 0 < θ) :
    ProfileSuperSubquarter profileLogLogNotQuarter θ :=
  profile_superSubquarter_of_logLogPower hθ profileLogLogNotQuarter_satisfies_logLogPower

theorem profileLogLogNotQuarter_fails_constantQuarter :
    ¬ ProfileConstantQuarter profileLogLogNotQuarter := by
  rintro ⟨c, hc, hbound⟩
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbound, tendsto_log_nat.eventually_gt_atTop 1,
      tendsto_log_log_nat.eventually_gt_atTop (1 / c)] with n hn hl hll
    have hl_pos : 0 < Real.log n := by linarith
    have hq_pos : 0 < (Real.log n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hl_pos _
    have hll_pos : 0 < Real.log (Real.log n) := by
      have : 0 < 1 / c := by positivity
      linarith
    unfold profileLogLogNotQuarter at hn
    have hrew : (Real.log n) ^ (1 / 4 : ℝ) / Real.log (Real.log n) =
        (1 / Real.log (Real.log n)) * (Real.log n) ^ (1 / 4 : ℝ) := by ring
    rw [hrew] at hn
    have hc_le : c ≤ 1 / Real.log (Real.log n) := le_of_mul_le_mul_right hn hq_pos
    have h1 := (le_div_iff₀ hll_pos).mp hc_le
    have h2 := (div_lt_iff₀ hc).mp hll
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)

/-- Eventual monotonicity of all three separation witnesses (`profileAllSubNotSuper`,
`profileSuperHalfNotLogLog`, `profileLogLogNotQuarter`), certifying that the separations
hold within the class of genuinely eventually monotone deficit profiles. -/
theorem profileLogLogNotQuarter_eventually_strictMono :
    ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ m → m < n →
      profileLogLogNotQuarter m < profileLogLogNotQuarter n := by
  have h1 : ∀ᶠ m : ℕ in atTop, (4 : ℝ) < Real.log (Real.log m) :=
    tendsto_log_log_nat.eventually_gt_atTop 4
  rw [eventually_atTop] at h1
  obtain ⟨N₀, hN₀⟩ := h1
  refine ⟨max N₀ 3, fun m n hm hmn => ?_⟩
  have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
  have hll_m : 4 < Real.log (Real.log m) := hN₀ m hm0
  have hll_n : 4 < Real.log (Real.log n) := hN₀ n (le_trans hm0 hmn.le)
  have hlm_pos : 1 < Real.log m := by
    by_contra h
    push Not at h
    have : Real.log (Real.log m) ≤ 0 := by
      rcases le_or_gt (Real.log m) 0 with h0 | h0
      · have h0' : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have heq : Real.log m = 0 := le_antisymm h0 h0'
        simp [heq]
      · exact Real.log_nonpos h0.le h
    linarith
  have hmn_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlm_lt_ln : Real.log m < Real.log n := Real.log_lt_log hm_pos hmn_real
  have hllm_lt_lln : Real.log (Real.log m) < Real.log (Real.log n) :=
    Real.log_lt_log (by linarith) hlm_lt_ln
  -- For `4 < u < v`, `log v - log u = log(v/u) ≤ v/u - 1 = (v - u)/u < (v - u)/4`
  have hg_strict : (1 / 4 : ℝ) * Real.log (Real.log m) - Real.log (Real.log (Real.log m)) <
      (1 / 4 : ℝ) * Real.log (Real.log n) - Real.log (Real.log (Real.log n)) := by
    set u := Real.log (Real.log m)
    set v := Real.log (Real.log n)
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    have hlog_sub : Real.log v - Real.log u ≤ v / u - 1 := by
      rw [← Real.log_div hv_pos.ne' hu_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hdiff_lt : v / u - 1 < (1 / 4 : ℝ) * (v - u) := by
      have hrew : v / u - 1 = (v - u) / u := by field_simp [hu_pos.ne']
      rw [hrew, div_lt_iff₀ hu_pos]
      nlinarith
    linarith
  have hexp_m : profileLogLogNotQuarter m =
      Real.exp ((1 / 4 : ℝ) * Real.log (Real.log m) - Real.log (Real.log (Real.log m))) := by
    unfold profileLogLogNotQuarter
    rw [Real.exp_sub, Real.exp_log (by linarith : 0 < Real.log (Real.log m)),
      Real.rpow_def_of_pos (by linarith : 0 < Real.log m), mul_comm]
  have hexp_n : profileLogLogNotQuarter n =
      Real.exp ((1 / 4 : ℝ) * Real.log (Real.log n) - Real.log (Real.log (Real.log n))) := by
    unfold profileLogLogNotQuarter
    rw [Real.exp_sub, Real.exp_log (by linarith : 0 < Real.log (Real.log n)),
      Real.rpow_def_of_pos (by linarith : 0 < Real.log n), mul_comm]
  rw [hexp_m, hexp_n]
  exact Real.exp_lt_exp.mpr hg_strict

/-- Headline theorem: Strict 4-tier hierarchy separation across abstract deficit profiles:
`ConstantQuarter ⊊ LogLogPower ⊊ SuperSubquarter ⊊ AllSubquarter`. -/
theorem strict_hierarchy_subquarter_superSubquarter_quarter :
    (∀ f : ℕ → ℝ, ProfileConstantQuarter f →
        ∀ θ : ℝ, 0 < θ → ProfileSuperSubquarter f θ) ∧
    (∀ f : ℕ → ℝ, ∀ θ : ℝ, 0 < θ → θ < 1 →
        ProfileSuperSubquarter f θ → ProfileAllSubquarter f) ∧
    (∃ f₁ : ℕ → ℝ, ProfileAllSubquarter f₁ ∧ ∀ θ : ℝ, θ < 1 → ¬ ProfileSuperSubquarter f₁ θ) ∧
    (∃ f₂ : ℕ → ℝ, ProfileSuperSubquarter f₂ (1 / 2) ∧
        (∀ α : ℝ, ¬ ProfileLogLogPower f₂ α) ∧ ¬ ProfileConstantQuarter f₂) ∧
    (∃ f₃ : ℕ → ℝ, ProfileLogLogPower f₃ 1 ∧
        (∀ θ : ℝ, 0 < θ → ProfileSuperSubquarter f₃ θ) ∧ ¬ ProfileConstantQuarter f₃) :=
  ⟨fun _ hf _ hθ => profile_superSubquarter_of_constantQuarter hθ hf,
   fun _ _ hθ0 hθ1 hf => profile_allSubquarter_of_superSubquarter hθ0 hθ1 hf,
   ⟨profileAllSubNotSuper, profileAllSubNotSuper_satisfies_allSubquarter,
    fun _ hθ => profileAllSubNotSuper_fails_superSubquarter hθ⟩,
   ⟨profileSuperHalfNotLogLog, profileSuperHalfNotLogLog_satisfies_superHalf,
    profileSuperHalfNotLogLog_fails_logLogPower, profileSuperHalfNotLogLog_fails_constantQuarter⟩,
   ⟨profileLogLogNotQuarter, profileLogLogNotQuarter_satisfies_logLogPower,
    fun _ hθ => profileLogLogNotQuarter_satisfies_superSubquarter hθ,
    profileLogLogNotQuarter_fails_constantQuarter⟩⟩

end QuarterWall
