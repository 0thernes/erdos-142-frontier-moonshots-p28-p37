import QuarterWall.Core

/-!
# Obstruction A: Epoch-Restart Exponent Blowup & Dynamic Optimization (`QuarterWall.ObstructionA`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Formalizes the exact epoch-restart slope and reserve envelope from `R3.PhysicalFullEpoch` and
`R3.QuarterEpochBudget` (`roth-subquarter`), proving:
1. **Strict positivity of `slope c`** (`slope_pos_of_mem`) for every `0 < c ≤ 1/16`, together
   with tight two-sided analytic bounds (`slope_le_linear_over_log`, `slope_ge_lower`) and
   `slope c → 0` as `c → 0+`.
2. **Obstruction A (`fixed_c_epoch_strictly_superquadratic`)**: Any fixed-`c` restart budget
   with `m ≥ 1` restarts strictly inflates `L^2` by the positive power `L^(m * slope c)`, so
   `epochReserve C c L m / L^2 → +∞` and fixed-parameter epoch walking cannot achieve `O(L^2)`.
3. **Dynamic `c(L)` Compression (`dynamic_slope_asymptotic`,
   `dynamic_compression_beats_every_polynomial`)**: Setting `c(L) = (log L)^(-α)` compresses
   the polynomial blowup `L^ε` down to a sub-polynomial factor `exp(O((log L)^β))` (`β < 1`),
   strictly beating every polynomial loss `L^ε`.
4. **Uniform Dynamic Tradeoff Barrier (`prefactor_times_slope_unbounded`)**: Pairing the
   `slope c` exponent with the `133 + 9/(c/16)` crossing fee from `R3.PhysicalFullEpoch.factor`
   forces `inf_{c ∈ (0, 1/16]} ((133 + 9/(c/16)) * L^(slope c)) → +∞` as `L → ∞`, proving that
   no choice of `c = c(L)` (fixed or dynamic!) yields an `O(1)` restart factor.
-/

open Filter Asymptotics

namespace QuarterWall.ObstructionA

/-- The exact mixed-moment epoch slope from `R3.PhysicalFullEpoch.slope`:
`slope c = log(1 + 3c) / log(1 / (4c))`. -/
noncomputable def slope (c : ℝ) : ℝ :=
  Real.log (1 + 3 * c) / Real.log (1 / (4 * c))

/-- The exact `m`-epoch entropy reserve envelope from `R3.QuarterEpochBudget.walk`:
`128 * L^2 * (C * L^(slope c))^m`. -/
noncomputable def epochReserve (C c L : ℝ) (m : ℕ) : ℝ :=
  128 * L ^ 2 * (C * L ^ slope c) ^ m

/-- The single-epoch crossing fee times slope growth factor appearing in
`R3.PhysicalFullEpoch.factor`: `(133 + 9 / (c / 16)) * L^(slope c)`. -/
noncomputable def crossingFactor (c L : ℝ) : ℝ :=
  (133 + 9 / (c / 16)) * L ^ slope c

/-! ### Exact properties of `slope c` on `(0, 1/16]` -/

theorem log_inv_four_pos {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    0 < Real.log (1 / (4 * c)) := by
  apply Real.log_pos
  rw [one_lt_div (by positivity : 0 < 4 * c)]
  linarith

theorem log_inv_four_ge_log_four {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    Real.log 4 ≤ Real.log (1 / (4 * c)) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (by positivity : 0 < 4 * c)]
  linarith

/-- For every `0 < c ≤ 1/16`, `slope c` is strictly positive. -/
theorem slope_pos_of_mem {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    0 < slope c := by
  unfold slope
  apply div_pos
  · exact Real.log_pos (by linarith)
  · exact log_inv_four_pos hc hc'

/-- Tight upper bound: `slope c ≤ (3 * c) / log(1 / (4 * c))` for `0 < c ≤ 1/16`. -/
theorem slope_le_linear_over_log {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    slope c ≤ (3 * c) / Real.log (1 / (4 * c)) := by
  unfold slope
  apply div_le_div_of_nonneg_right _ (log_inv_four_pos hc hc').le
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 3 * c)
  linarith

/-- Tight lower bound: `(3 * c / (1 + 3 * c)) / log(1 / (4 * c)) ≤ slope c` for `0 < c ≤ 1/16`. -/
theorem slope_ge_lower {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    (3 * c / (1 + 3 * c)) / Real.log (1 / (4 * c)) ≤ slope c := by
  unfold slope
  apply div_le_div_of_nonneg_right _ (log_inv_four_pos hc hc').le
  have hpos : (0 : ℝ) < 1 + 3 * c := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 + 3 * c)⁻¹ = 3 * c / (1 + 3 * c) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Simpler uniform lower bound on `(0, 1/16]`: `(3/2) * c / log(1/(4c)) ≤ slope c`. -/
theorem slope_ge_three_halves {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    (3 / 2 * c) / Real.log (1 / (4 * c)) ≤ slope c := by
  refine le_trans ?_ (slope_ge_lower hc hc')
  apply div_le_div_of_nonneg_right _ (log_inv_four_pos hc hc').le
  have hpos : (0 : ℝ) < 1 + 3 * c := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- `slope c → 0` as `c → 0+`. -/
theorem slope_tendsto_zero :
    Tendsto slope (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hupper : Tendsto (fun c : ℝ => 3 * c / Real.log 4) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun c : ℝ => 3 * c / Real.log 4) (nhds 0) (nhds (3 * 0 / Real.log 4)) :=
      ((continuous_id.const_mul 3).div_const (Real.log 4)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with c hc hlt
    exact (slope_pos_of_mem hc hlt.le).le
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with c hc hlt
    have hc_pos : 0 < c := hc
    have h1 := slope_le_linear_over_log hc_pos hlt.le
    have h2 : (3 * c) / Real.log (1 / (4 * c)) ≤ (3 * c) / Real.log 4 :=
      div_le_div_of_nonneg_left (by positivity) hlog4_pos (log_inv_four_ge_log_four hc_pos hlt.le)
    exact h1.trans h2

/-! ### Epoch walk recurrence, exactness, and Obstruction A -/

/-- The scalar epoch-walk recurrence from `R3.QuarterEpochBudget.walk`. -/
theorem epoch_walk_bound {C c L : ℝ} {m : ℕ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (P : ℕ → ℝ) (h0 : P 0 ≤ 128 * L ^ 2)
    (hstep : ∀ i < m, P (i + 1) ≤ (C * L ^ slope c) * P i) :
    P m ≤ epochReserve C c L m := by
  let D := C * L ^ slope c
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg hL _)
  have hrec : ∀ i ≤ m, P i ≤ 128 * L ^ 2 * D ^ i := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hlt : i < m := by omega
      calc P (i + 1)
          ≤ D * P i := hstep i hlt
        _ ≤ D * (128 * L ^ 2 * D ^ i) := mul_le_mul_of_nonneg_left (ih (by omega)) hD
        _ = 128 * L ^ 2 * D ^ (i + 1) := by rw [pow_succ]; ring
  exact hrec m le_rfl

/-- Exact sharpness of the epoch-walk envelope: the geometric trajectory attains equality. -/
theorem epoch_walk_tight (C c L : ℝ) (m : ℕ) :
    let P : ℕ → ℝ := fun i => 128 * L ^ 2 * (C * L ^ slope c) ^ i
    P 0 = 128 * L ^ 2 ∧
    (∀ i < m, P (i + 1) = (C * L ^ slope c) * P i) ∧
    P m = epochReserve C c L m := by
  refine ⟨by simp, fun i _ => ?_, rfl⟩
  rw [pow_succ]
  ring

/-- Exact power-law identity for the `m`-epoch reserve envelope (`L > 0`). -/
theorem fixed_c_epoch_exact_exponent {C c L : ℝ} {m : ℕ} (hL : 0 < L) :
    epochReserve C c L m = (128 * C ^ m) * L ^ (2 + (m : ℝ) * slope c) := by
  unfold epochReserve
  rw [mul_pow, Real.rpow_add hL, Real.rpow_two, mul_comm (m : ℝ) (slope c),
    Real.rpow_mul hL.le, Real.rpow_natCast]
  ring

/-- **Obstruction A (Fixed-`c` Epoch-Restart Superquadratic Blowup)**:
For any fixed `0 < c ≤ 1/16`, `C ≥ 1`, and `m ≥ 1` restarts, the ratio
`epochReserve C c L m / L^2` grows as a positive power `L^(m * slope c) → +∞`,
so no constant `A` satisfies `epochReserve C c L m ≤ A * L^2` for large `L`. -/
theorem fixed_c_epoch_ratio_tendsto_atTop {C c : ℝ} {m : ℕ}
    (hc : 0 < c) (hc' : c ≤ 1 / 16) (hC : 1 ≤ C) (hm : 1 ≤ m) :
    Tendsto (fun L : ℝ => epochReserve C c L m / L ^ 2) atTop atTop := by
  have hexp : 0 < (m : ℝ) * slope c :=
    mul_pos (by exact_mod_cast hm) (slope_pos_of_mem hc hc')
  have hcoeff : 0 < 128 * C ^ m := by positivity
  have hpow : Tendsto (fun L : ℝ => (128 * C ^ m) * L ^ ((m : ℝ) * slope c)) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop hcoeff
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [fixed_c_epoch_exact_exponent hL, Real.rpow_add hL, Real.rpow_two]
  field_simp [hL.ne']

theorem fixed_c_epoch_strictly_superquadratic {C c : ℝ} {m : ℕ}
    (hc : 0 < c) (hc' : c ≤ 1 / 16) (hC : 1 ≤ C) (hm : 1 ≤ m) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, A * L ^ 2 < epochReserve C c L m := by
  have hlim := fixed_c_epoch_ratio_tendsto_atTop hc hc' hC hm
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_gt_atTop A] with L hL hgt
  have hsq : 0 < L ^ 2 := sq_pos_of_pos hL
  exact (lt_div_iff₀ hsq).mp hgt

/-! ### Dynamic `c(L) = (log L)^(-α)` Compression -/

/-- **Dynamic `c(L)` Asymptotic Compression**:
Setting `c(L) = (log L)^(-α)` (`α > 0`) with restart budget `M(L) ≤ K * (log L)^γ`
(`0 ≤ γ < α`), the exponent inflation `L^(M(L) * slope(c(L)))` is compressed to
`exp((6 * K / α) * (log L)^(1 - (α - γ)))`, strictly sub-polynomial since `1 - (α - γ) < 1`. -/
theorem dynamic_slope_asymptotic {α γ K : ℝ} (hα : 0 < α)
    (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop,
      0 < (Real.log L) ^ (-α) ∧
      (Real.log L) ^ (-α) ≤ 1 / 16 ∧
      slope ((Real.log L) ^ (-α)) ≤
        (6 / α) * (Real.log L) ^ (-α) / Real.log (Real.log L) ∧
      L ^ ((K * (Real.log L) ^ γ) * slope ((Real.log L) ^ (-α))) ≤
        Real.exp ((6 * K / α) * (Real.log L) ^ (1 - (α - γ))) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll : Tendsto (fun L : ℝ => Real.log (Real.log L)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpow : Tendsto (fun L : ℝ => (Real.log L) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hlog.eventually_gt_atTop 1,
    hll.eventually_ge_atTop (max 1 (2 * Real.log 4 / α)),
    hpow.eventually_ge_atTop 16] with L hL1 hl hll_big hpow16
  have hl_pos : 0 < Real.log L := by linarith
  have hll_pos : 0 < Real.log (Real.log L) := by
    have : 1 ≤ Real.log (Real.log L) := le_trans (le_max_left _ _) hll_big
    linarith
  have hll_ge1 : 1 ≤ Real.log (Real.log L) := le_trans (le_max_left _ _) hll_big
  set c := (Real.log L) ^ (-α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hl_pos (-α)
  have hc_eq : c = ((Real.log L) ^ α)⁻¹ := Real.rpow_neg hl_pos.le α
  have hc_le : c ≤ 1 / 16 := by
    rw [hc_eq, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 16) hpow16
  -- Lower bound `log(1 / (4 * c)) = α * log(log L) - log 4 ≥ (α / 2) * log(log L)`
  have hinv_eq : 1 / (4 * c) = (Real.log L) ^ α / 4 := by
    rw [hc_eq]
    field_simp [(Real.rpow_pos_of_pos hl_pos α).ne']
  have hlog_inv : (α / 2) * Real.log (Real.log L) ≤ Real.log (1 / (4 * c)) := by
    rw [hinv_eq, Real.log_div (Real.rpow_pos_of_pos hl_pos α).ne' (by norm_num),
      Real.log_rpow hl_pos]
    have hge : 2 * Real.log 4 / α ≤ Real.log (Real.log L) := le_trans (le_max_right _ _) hll_big
    have hmul : 2 * Real.log 4 ≤ α * Real.log (Real.log L) := by
      have := (div_le_iff₀ hα).mp hge
      linarith
    linarith
  have hslope_le : slope c ≤ (6 / α) * c / Real.log (Real.log L) := by
    have h1 := slope_le_linear_over_log hc_pos hc_le
    have hden_pos : 0 < (α / 2) * Real.log (Real.log L) := by positivity
    have h2 : (3 * c) / Real.log (1 / (4 * c)) ≤ (3 * c) / ((α / 2) * Real.log (Real.log L)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hlog_inv
    have h3 : (3 * c) / ((α / 2) * Real.log (Real.log L)) =
        (6 / α) * c / Real.log (Real.log L) := by
      field_simp [hα.ne', hll_pos.ne']
      ring
    linarith
  have hexp_bound : L ^ ((K * (Real.log L) ^ γ) * slope c) ≤
      Real.exp ((6 * K / α) * (Real.log L) ^ (1 - (α - γ))) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < L)]
    apply Real.exp_le_exp.mpr
    have hfac_nonneg : 0 ≤ Real.log L * (K * (Real.log L) ^ γ) := by positivity
    have hstep1 : Real.log L * ((K * (Real.log L) ^ γ) * slope c) ≤
        Real.log L * ((K * (Real.log L) ^ γ) * ((6 / α) * c / Real.log (Real.log L))) := by
      have := mul_le_mul_of_nonneg_left hslope_le hfac_nonneg
      linarith
    have hstep2 : (6 / α) * c / Real.log (Real.log L) ≤ (6 / α) * c :=
      div_le_self (by positivity) hll_ge1
    have hstep3 : Real.log L * ((K * (Real.log L) ^ γ) * ((6 / α) * c / Real.log (Real.log L))) ≤
        Real.log L * ((K * (Real.log L) ^ γ) * ((6 / α) * c)) := by
      have := mul_le_mul_of_nonneg_left hstep2 hfac_nonneg
      linarith
    have hpow_comb : Real.log L * ((K * (Real.log L) ^ γ) * ((6 / α) * c)) =
        (6 * K / α) * (Real.log L) ^ (1 - (α - γ)) := by
      have h1 : Real.log L * (Real.log L) ^ γ * (Real.log L) ^ (-α) =
          (Real.log L) ^ (1 - (α - γ)) := by
        calc Real.log L * (Real.log L) ^ γ * (Real.log L) ^ (-α)
            = (Real.log L) ^ (1 : ℝ) * (Real.log L) ^ γ * (Real.log L) ^ (-α) := by
              rw [Real.rpow_one]
          _ = (Real.log L) ^ (1 + γ) * (Real.log L) ^ (-α) := by
              rw [← Real.rpow_add hl_pos]
          _ = (Real.log L) ^ (1 + γ + (-α)) := by
              rw [← Real.rpow_add hl_pos]
          _ = (Real.log L) ^ (1 - (α - γ)) := by congr 1; ring
      calc Real.log L * ((K * (Real.log L) ^ γ) * ((6 / α) * (Real.log L) ^ (-α)))
          = (6 * K / α) * (Real.log L * (Real.log L) ^ γ * (Real.log L) ^ (-α)) := by ring
        _ = (6 * K / α) * (Real.log L) ^ (1 - (α - γ)) := by rw [h1]
    linarith
  exact ⟨hc_pos, hc_le, hslope_le, hexp_bound⟩

/-- Dynamic compression strictly beats every fixed polynomial inflation `L^ε` (`ε > 0`)
whenever `γ < α`. -/
theorem dynamic_compression_beats_every_polynomial {α γ K ε : ℝ}
    (hα : 0 < α) (hγα : γ < α) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      L ^ ((K * (Real.log L) ^ γ) * slope ((Real.log L) ^ (-α))) < L ^ ε := by
  have hdiff : 0 < α - γ := sub_pos.mpr hγα
  have hgrow : Tendsto (fun L : ℝ => (Real.log L) ^ (α - γ)) atTop atTop :=
    (tendsto_rpow_atTop hdiff).comp Real.tendsto_log_atTop
  filter_upwards [dynamic_slope_asymptotic hα hK,
    eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    hgrow.eventually_gt_atTop ((6 * K / α) / ε)] with L hd hL1 hl hbig
  have hl_pos : 0 < Real.log L := zero_lt_one.trans hl
  have hbound := hd.2.2.2
  have hpow_id : (Real.log L) ^ (1 - (α - γ)) * (Real.log L) ^ (α - γ) = Real.log L := by
    rw [← Real.rpow_add hl_pos]
    norm_num
  have hlt1 : 6 * K / α < ε * (Real.log L) ^ (α - γ) := by
    have := (div_lt_iff₀ hε).mp hbig
    linarith only [this]
  have hlt2 : (6 * K / α) * (Real.log L) ^ (1 - (α - γ)) < ε * Real.log L := by
    have hmul := mul_lt_mul_of_pos_right hlt1 (Real.rpow_pos_of_pos hl_pos (1 - (α - γ)))
    calc (6 * K / α) * (Real.log L) ^ (1 - (α - γ))
        < ε * (Real.log L) ^ (α - γ) * (Real.log L) ^ (1 - (α - γ)) := hmul
      _ = ε * ((Real.log L) ^ (1 - (α - γ)) * (Real.log L) ^ (α - γ)) := by ring
      _ = ε * Real.log L := by rw [hpow_id]
  have hrhs : Real.exp ((6 * K / α) * (Real.log L) ^ (1 - (α - γ))) < L ^ ε := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hL1)]
    apply Real.exp_lt_exp.mpr
    linarith only [hlt2]
  exact lt_of_le_of_lt hbound hrhs

/-! ### Uniform Dynamic Tradeoff Barrier (`crossingFactor c L → ∞` uniformly in `c`) -/

/-- **Uniform Dynamic Tradeoff Barrier**:
Even allowing `c = c(L) ∈ (0, 1/16]` to vary arbitrarily with `L`, the single-epoch factor
`crossingFactor c L = (133 + 9 / (c / 16)) * L^(slope c)` diverges uniformly to `+∞` as `L → ∞`.
Eliminating `O(1)`-blocking blowup in `Obstruction A` therefore requires removing the restart
crossing fee itself, not merely tuning `c(L)`. -/
theorem prefactor_times_slope_unbounded (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ c : ℝ, 0 < c → c ≤ 1 / 16 → B ≤ crossingFactor c L := by
  let B' := max B 1
  have hB' : 1 ≤ B' := le_max_right B 1
  have hB_le : B ≤ B' := le_max_left B 1
  have hlim_ratio : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    QuarterWall.tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlim_comp := hlim_ratio.comp Real.tendsto_log_atTop
  have hpow_half : Tendsto (fun L : ℝ => (Real.log L) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hlogB'_pos : 0 < 3 / (Real.log B' + 1) := by
    have : 0 ≤ Real.log B' := Real.log_nonneg hB'
    positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    hpow_half.eventually_ge_atTop (B' / 144),
    hlim_comp.eventually (Iio_mem_nhds hlogB'_pos)] with L hL1 hl hll hhalf hsmall
  intro c hc hc'
  change 0 < Real.log (Real.log L) at hll
  have hl_pos : 0 < Real.log L := by linarith
  have hL_pos : 0 < L := by linarith
  have hhalf_pos : 0 < (Real.log L) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl_pos _
  have hfee_ge1 : 1 ≤ 133 + 9 / (c / 16) := by
    have : 0 < 9 / (c / 16) := by positivity
    linarith
  have hpow_ge1 : 1 ≤ L ^ slope c := Real.one_le_rpow hL1.le (slope_pos_of_mem hc hc').le
  rcases le_or_gt c ((Real.log L) ^ (-(1 / 2 : ℝ))) with hc_small | hc_large
  · -- Case 1: small `c ≤ (log L)^(-1/2)` blows up the crossing fee `144 / c`
    have hinv_c : (Real.log L) ^ (1 / 2 : ℝ) ≤ 1 / c := by
      rw [Real.rpow_neg hl_pos.le] at hc_small
      rw [one_div c]
      exact (le_inv_comm₀ hc hhalf_pos).mp hc_small
    have hfee_big : B' ≤ 133 + 9 / (c / 16) := by
      have h144 : 9 / (c / 16) = 144 * (1 / c) := by field_simp [hc.ne']; ring
      have h1 : B' ≤ 144 * (Real.log L) ^ (1 / 2 : ℝ) := by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 144)).mp hhalf
        linarith
      nlinarith
    have hprod : B' ≤ crossingFactor c L := by
      unfold crossingFactor
      calc B' = B' * 1 := (mul_one B').symm
        _ ≤ (133 + 9 / (c / 16)) * L ^ slope c :=
          mul_le_mul hfee_big hpow_ge1 zero_le_one (by linarith)
    exact hB_le.trans hprod
  · -- Case 2: larger `c > (log L)^(-1/2)` blows up `L^(slope c)`
    have hinv_lt : 1 / (4 * c) < (Real.log L) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hl_pos.le] at hc_large
      have h1 : 1 / c < (Real.log L) ^ (1 / 2 : ℝ) := by
        rw [one_div c]
        exact (inv_lt_comm₀ hhalf_pos hc).mp hc_large
      have h2 : 1 / (4 * c) = (1 / 4) * (1 / c) := by ring
      rw [h2]
      linarith
    have hlog_inv_lt : Real.log (1 / (4 * c)) ≤ (1 / 2 : ℝ) * Real.log (Real.log L) := by
      have h1 := Real.log_le_log (by positivity : 0 < 1 / (4 * c)) hinv_lt.le
      rwa [Real.log_rpow hl_pos] at h1
    have hslope_lb : (3 * (Real.log L) ^ (-(1 / 2 : ℝ))) / Real.log (Real.log L) ≤ slope c := by
      have h1 := slope_ge_three_halves hc hc'
      have h2 : (3 / 2 * (Real.log L) ^ (-(1 / 2 : ℝ))) / ((1 / 2 : ℝ) * Real.log (Real.log L)) ≤
          (3 / 2 * c) / Real.log (1 / (4 * c)) := by
        calc (3 / 2 * (Real.log L) ^ (-(1 / 2 : ℝ))) / ((1 / 2 : ℝ) * Real.log (Real.log L))
            ≤ (3 / 2 * c) / ((1 / 2 : ℝ) * Real.log (Real.log L)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (3 / 2 * c) / Real.log (1 / (4 * c)) :=
              div_le_div_of_nonneg_left (by positivity) (log_inv_four_pos hc hc') hlog_inv_lt
      have h3 : (3 / 2 * (Real.log L) ^ (-(1 / 2 : ℝ))) / ((1 / 2 : ℝ) * Real.log (Real.log L)) =
          (3 * (Real.log L) ^ (-(1 / 2 : ℝ))) / Real.log (Real.log L) := by
        field_simp [hll.ne']
      linarith
    have hexp_ge : Real.log B' ≤ Real.log L * slope c := by
      have hlogB'_nn : 0 ≤ Real.log B' := Real.log_nonneg hB'
      change Real.log (Real.log L) / (Real.log L) ^ (1 / 2 : ℝ) < 3 / (Real.log B' + 1) at hsmall
      have hcross : (Real.log B' + 1) * Real.log (Real.log L) < 3 * (Real.log L) ^ (1 / 2 : ℝ) := by
        have := (div_lt_div_iff₀ hhalf_pos (by linarith : 0 < Real.log B' + 1)).mp hsmall
        linarith
      have hdiv_ge : Real.log B' ≤ 3 * (Real.log L) ^ (1 / 2 : ℝ) / Real.log (Real.log L) := by
        rw [le_div_iff₀ hll]
        nlinarith
      have hident : Real.log L * ((3 * (Real.log L) ^ (-(1 / 2 : ℝ))) / Real.log (Real.log L)) =
          3 * (Real.log L) ^ (1 / 2 : ℝ) / Real.log (Real.log L) := by
        have hpow_mul : Real.log L * (Real.log L) ^ (-(1 / 2 : ℝ)) = (Real.log L) ^ (1 / 2 : ℝ) := by
          calc Real.log L * (Real.log L) ^ (-(1 / 2 : ℝ))
              = (Real.log L) ^ (1 : ℝ) * (Real.log L) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = (Real.log L) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hl_pos _ _).symm
            _ = (Real.log L) ^ (1 / 2 : ℝ) := by norm_num
        calc Real.log L * ((3 * (Real.log L) ^ (-(1 / 2 : ℝ))) / Real.log (Real.log L))
            = 3 * (Real.log L * (Real.log L) ^ (-(1 / 2 : ℝ))) / Real.log (Real.log L) := by ring
          _ = 3 * (Real.log L) ^ (1 / 2 : ℝ) / Real.log (Real.log L) := by rw [hpow_mul]
      have hmul_le := mul_le_mul_of_nonneg_left hslope_lb hl_pos.le
      linarith
    have hpow_big : B' ≤ L ^ slope c := by
      rw [Real.rpow_def_of_pos hL_pos]
      calc B' = Real.exp (Real.log B') := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log L * slope c) := Real.exp_le_exp.mpr hexp_ge
    have hprod : B' ≤ crossingFactor c L := by
      unfold crossingFactor
      calc B' = 1 * B' := (one_mul B').symm
        _ ≤ (133 + 9 / (c / 16)) * L ^ slope c :=
          mul_le_mul hfee_ge1 hpow_big (by linarith) (by linarith)
    exact hB_le.trans hprod

end QuarterWall.ObstructionA
