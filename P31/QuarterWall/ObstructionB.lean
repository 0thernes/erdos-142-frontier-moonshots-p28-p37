import QuarterWall.Core
import Mathlib.Topology.Order.IntermediateValue

/-!
# Obstruction B: Terminal Bohr-Radius `log^2 L` Wall & Exact Sharp Reduction (`QuarterWall.ObstructionB`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Formalizes:
1. The verbatim `Run n` density-increment accounting structure from `R3.Iteration`.
2. **Obstruction B (`log_sq_bohr_obstruction_blocks_quarter_constant`)**:
   Under a terminal Bohr-radius inequality `log N ≤ C * L^4 * (log L)^2`:
   - The exact implied deficit `L_implied(N)` satisfies
     `L_implied(N) ≥ (16/C)^(1/4) * (log N)^(1/4) / (log log N)^(1/2)` — strictly stronger than
     `SuperSubquarterBound θ` for ALL `θ > 0` (including `ManuscriptBound` at `θ = 2/3`).
   - **Sharp Impossibility:** `L_implied(N) / (log N)^(1/4) → 0` as `N → ∞`, so for EVERY `c > 0`,
     eventually `L_implied(N) < c * (log N)^(1/4)`. Thus the `log^2 L` Bohr-radius loss alone is
     an insurmountable wall to `ConstantQuarterBound` (`s = 1/4`).
3. **Exact Sharp Reduction (`constantQuarterBound_of_sharpQuarticRuns`)**:
   Removing BOTH `L^ε` and `log^2 L` via either:
   - **Route B1 (`SharpStepRuns`)**: `rank_step ≤ K * L^2 * gain` and `radius_step ≤ K * δ`, or
   - **Route B2 (`SubcubicRankRuns`)**: `rank_step ≤ (K * L^2 / (log(2+L))^2) * gain` and
     `radius_step ≤ K * δ * (log(2+L))^2` (saving `log^2 L` in rank to pay for `log^2 L` in radius)
   implies **`ConstantQuarterBound`** (`FixedPowerUpper (1/4)`) unconditionally on Mathlib's
   verbatim `rothNumberNat`.
-/

open Finset Filter Asymptotics

namespace QuarterWall.ObstructionB

/-! ### Verbatim scalar accounting for finite density-increment runs (from `R3.Iteration`) -/

/-- Summing scalar one-step cost inequalities in a finite run. -/
theorem sum_step_le {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i < n, f (i + 1) ≤ f i + g i) :
    f n ≤ f 0 + ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hs := h n (Nat.lt_succ_self n)
    rw [sum_range_succ]
    linarith

/-- A finite density-increment run recording log density deficits, gains, ranks,
and log inverse Bohr radii (verbatim from `R3.Iteration.Run`). -/
structure Run (n : ℕ) where
  defect : ℕ → ℝ
  gain : ℕ → ℝ
  rank : ℕ → ℝ
  logRadius : ℕ → ℝ
  terminal_defect : 0 ≤ defect n
  drop : ∀ i < n, defect (i + 1) + gain i ≤ defect i

theorem total_gain_le {n : ℕ} (r : Run n) :
    (∑ i ∈ range n, r.gain i) + r.defect n ≤ r.defect 0 := by
  have h := sum_step_le (n := n) (f := r.defect) (g := fun i => -r.gain i)
    (fun i hi => by linarith [r.drop i hi])
  simp only [sum_neg_distrib] at h
  linarith

theorem step_count_le {n : ℕ} (r : Run n) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ i < n, δ ≤ r.gain i) :
    (n : ℝ) ≤ r.defect 0 / δ := by
  apply (le_div_iff₀ hδ).2
  have hs : (∑ _i ∈ range n, δ) ≤ ∑ i ∈ range n, r.gain i :=
    sum_le_sum (fun i hi => h i (mem_range.mp hi))
  simp at hs
  linarith [total_gain_le r, r.terminal_defect]

theorem terminal_rank_le {n : ℕ} (r : Run n) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i < n, r.rank (i + 1) ≤ r.rank i + C * r.gain i) :
    r.rank n ≤ r.rank 0 + C * r.defect 0 := by
  have hsum := sum_step_le h
  rw [← mul_sum] at hsum
  apply hsum.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hC
  linarith [total_gain_le r, r.terminal_defect]

theorem terminal_radius_le {n : ℕ} (r : Run n) {δ H : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hgain : ∀ i < n, δ ≤ r.gain i)
    (h : ∀ i < n, r.logRadius (i + 1) ≤ r.logRadius i + H) :
    r.logRadius n ≤ r.logRadius 0 + (r.defect 0 / δ) * H := by
  have hsum := sum_step_le (n := n) (f := r.logRadius) (g := fun _ => H) h
  simpa using hsum.trans (add_le_add_right
    ((by simpa using mul_le_mul_of_nonneg_right (step_count_le r hδ hgain) hH) :
      (∑ _i ∈ range n, H) ≤ (r.defect 0 / δ) * H) (r.logRadius 0))

/-! ### Obstruction B: Exact analysis of `C * L^4 * (log L)^2 = log N` -/

/-- The Bohr-radius-obstructed terminal quartic envelope `C * x^4 * (log x)^2`. -/
noncomputable def logSqEnvelope (C x : ℝ) : ℝ := C * x ^ 4 * (Real.log x) ^ 2

theorem logSqEnvelope_strictMonoOn {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (logSqEnvelope C) (Set.Ici 2) := by
  intro x hx y hy hxy
  unfold logSqEnvelope
  have hx_pos : (0 : ℝ) < x := by
    have : (2 : ℝ) ≤ x := hx
    linarith
  have hy_pos : (0 : ℝ) < y := lt_trans hx_pos hxy
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by have : (2 : ℝ) ≤ x := hx; linarith)
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx_pos hxy
  have hpow_lt : x ^ 4 < y ^ 4 := by gcongr
  have hsq_lt : (Real.log x) ^ 2 < (Real.log y) ^ 2 := by gcongr
  have h1 : C * x ^ 4 < C * y ^ 4 := mul_lt_mul_of_pos_left hpow_lt hC
  exact mul_lt_mul'' h1 hsq_lt (by positivity) (by positivity)

theorem logSqEnvelope_continuousOn (C : ℝ) :
    ContinuousOn (logSqEnvelope C) (Set.Ici 2) := by
  unfold logSqEnvelope
  refine ((continuousOn_const.mul (continuousOn_pow 4)).mul ?_)
  refine (Real.continuousOn_log.mono ?_).pow 2
  intro x hx
  have : (2 : ℝ) ≤ x := hx
  exact ne_of_gt (by linarith)

/-- Existence and uniqueness of the exact solution `x ≥ 2` to `C * x^4 * (log x)^2 = y`
for every `y ≥ C * 2^4 * (log 2)^2`. -/
theorem exists_unique_log_sq_solution {C y : ℝ} (hC : 0 < C) (hy : logSqEnvelope C 2 ≤ y) :
    ∃! x : ℝ, 2 ≤ x ∧ logSqEnvelope C x = y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := max 2 (y / (C * (Real.log 2) ^ 2))
  have h2M : 2 ≤ M := le_max_left _ _
  have hM_ge : y / (C * (Real.log 2) ^ 2) ≤ M := le_max_right _ _
  have hy_le_M : y ≤ logSqEnvelope C M := by
    unfold logSqEnvelope
    have hlogM : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) h2M
    have hsqM : (Real.log 2) ^ 2 ≤ (Real.log M) ^ 2 := by gcongr
    have hM4 : M ≤ M ^ 4 := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : y ≤ C * (Real.log 2) ^ 2 * M := by
      have := (div_le_iff₀ (by positivity : 0 < C * (Real.log 2) ^ 2)).mp hM_ge
      linarith
    calc y ≤ C * M * (Real.log 2) ^ 2 := by linarith
      _ ≤ C * M ^ 4 * (Real.log M) ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hM4 hC.le) hsqM (by positivity) (by positivity)
  have hcont : ContinuousOn (logSqEnvelope C) (Set.Icc 2 M) :=
    (logSqEnvelope_continuousOn C).mono (fun x hx => hx.1)
  have hmem : y ∈ Set.Icc (logSqEnvelope C 2) (logSqEnvelope C M) := ⟨hy, hy_le_M⟩
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc h2M hcont hmem
  refine ⟨x, ⟨hxIcc.1, hxeq⟩, ?_⟩
  intro x' ⟨hx'2, hx'eq⟩
  exact (logSqEnvelope_strictMonoOn hC).injOn hx'2 hxIcc.1 (hx'eq.trans hxeq.symm)

/-- The exact implied deficit `L_implied(N)` solving `C * L^4 * (log L)^2 = log N`
for sufficiently large `N` (defaulting to `2` below the threshold). -/
noncomputable def impliedDeficitLogSq (C : ℝ) (N : ℕ) : ℝ :=
  if h : 0 < C ∧ logSqEnvelope C 2 ≤ Real.log N then
    Classical.choose (exists_unique_log_sq_solution h.1 h.2).exists
  else
    2

/-- Specification of `impliedDeficitLogSq C N` for all sufficiently large `N`. -/
theorem impliedDeficitLogSq_spec {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ impliedDeficitLogSq C N ∧
      C * (impliedDeficitLogSq C N) ^ 4 * (Real.log (impliedDeficitLogSq C N)) ^ 2 = Real.log N := by
  filter_upwards [QuarterWall.tendsto_log_nat.eventually_ge_atTop (logSqEnvelope C 2)] with N hN
  have hcond : 0 < C ∧ logSqEnvelope C 2 ≤ Real.log N := ⟨hC, hN⟩
  unfold impliedDeficitLogSq
  simp only [hcond]
  exact Classical.choose_spec (exists_unique_log_sq_solution hC hN).exists

/-- `impliedDeficitLogSq C N → +∞` as `N → ∞`. -/
theorem impliedDeficitLogSq_tendsto_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (impliedDeficitLogSq C) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let M := max B 2
  have hM2 : 2 ≤ M := le_max_right B 2
  have hB_le : B ≤ M := le_max_left B 2
  have hev : ∀ᶠ N : ℕ in atTop,
      2 ≤ impliedDeficitLogSq C N ∧
      C * (impliedDeficitLogSq C N) ^ 4 * (Real.log (impliedDeficitLogSq C N)) ^ 2 = Real.log N ∧
      logSqEnvelope C M ≤ Real.log N := by
    filter_upwards [impliedDeficitLogSq_spec hC,
      QuarterWall.tendsto_log_nat.eventually_ge_atTop (logSqEnvelope C M)] with N hspec hbig
    exact ⟨hspec.1, hspec.2, hbig⟩
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h2, heq, hbig⟩ := hN₀ N hN
  have hle : M ≤ impliedDeficitLogSq C N := by
    by_contra hlt
    push Not at hlt
    have hstrict := logSqEnvelope_strictMonoOn hC h2 hM2 hlt
    unfold logSqEnvelope at hstrict hbig
    linarith
  exact hB_le.trans hle

/-- Elementary inversion lemma: whenever `2 ≤ L` and `log N ≤ C * L^4 * (log L)^2` with
`log N > 1` and `log(log N) ≥ 1`, we obtain the explicit lower bound
`L ≥ min(1, (16/C)^(1/4)) * (log N)^(1/4) / (log log N)^(1/2)`. -/
theorem log_sq_inversion_lower_pointwise {C L logN : ℝ}
    (hC : 0 < C) (hL : 2 ≤ L) (hlogN : 1 < logN) (hll : 1 ≤ Real.log logN)
    (hineq : logN ≤ C * L ^ 4 * (Real.log L) ^ 2) :
    min 1 ((16 / C) ^ (1 / 4 : ℝ)) * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) ≤ L := by
  have hlogN_pos : 0 < logN := by linarith
  have hll_pos : 0 < Real.log logN := by linarith
  have hll_sqrt_ge1 : 1 ≤ (Real.log logN) ^ (1 / 2 : ℝ) := Real.one_le_rpow hll (by norm_num)
  rcases le_or_gt L (logN ^ (1 / 4 : ℝ)) with hsmall | hlarge
  · -- Case 1: `L ≤ (log N)^(1/4)`, so `log L ≤ (1/4) * log(log N)`
    have hlogL_le : Real.log L ≤ (1 / 4 : ℝ) * Real.log logN := by
      have h1 := Real.log_le_log (by linarith : 0 < L) hsmall
      rwa [Real.log_rpow hlogN_pos] at h1
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hsq_le : (Real.log L) ^ 2 ≤ (1 / 16 : ℝ) * (Real.log logN) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlogL_nn hlogL_le 2
      linarith
    have hL4_ge : (16 / C) * (logN / (Real.log logN) ^ 2) ≤ L ^ 4 := by
      have h1 : logN ≤ C * L ^ 4 * ((1 / 16 : ℝ) * (Real.log logN) ^ 2) :=
        hineq.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      have hden_pos : 0 < C * (Real.log logN) ^ 2 := by positivity
      rw [show (16 / C) * (logN / (Real.log logN) ^ 2) = (16 * logN) / (C * (Real.log logN) ^ 2) by ring]
      rw [div_le_iff₀ hden_pos]
      linarith
    have hpow4 := Real.rpow_le_rpow (by positivity) hL4_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hL_rhs : (L ^ 4) ^ (1 / 4 : ℝ) = L := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_mul (by linarith)]
      norm_num
    have hL_lhs : ((16 / C) * (logN / (Real.log logN) ^ 2)) ^ (1 / 4 : ℝ) =
        (16 / C) ^ (1 / 4 : ℝ) * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hlogN_pos.le (by positivity),
        ← Real.rpow_natCast (Real.log logN) 2, ← Real.rpow_mul hll_pos.le]
      norm_num
      ring
    rw [hL_rhs, hL_lhs] at hpow4
    have hmin_le : min 1 ((16 / C) ^ (1 / 4 : ℝ)) ≤ (16 / C) ^ (1 / 4 : ℝ) := min_le_right _ _
    have hq_nn : 0 ≤ logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) := by positivity
    calc min 1 ((16 / C) ^ (1 / 4 : ℝ)) * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ)
        = min 1 ((16 / C) ^ (1 / 4 : ℝ)) * (logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (16 / C) ^ (1 / 4 : ℝ) * (logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hmin_le hq_nn
      _ = (16 / C) ^ (1 / 4 : ℝ) * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) := by ring
      _ ≤ L := hpow4
  · -- Case 2: `L > (log N)^(1/4)` immediately exceeds the lower bound
    have hmin_le1 : min 1 ((16 / C) ^ (1 / 4 : ℝ)) ≤ 1 := min_le_left _ _
    have hq_nn : 0 ≤ logN ^ (1 / 4 : ℝ) := Real.rpow_nonneg hlogN_pos.le _
    calc min 1 ((16 / C) ^ (1 / 4 : ℝ)) * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ)
        ≤ 1 * logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_le1 hq_nn) (by positivity)
      _ = logN ^ (1 / 4 : ℝ) / (Real.log logN) ^ (1 / 2 : ℝ) := by rw [one_mul]
      _ ≤ logN ^ (1 / 4 : ℝ) := div_le_self hq_nn hll_sqrt_ge1
      _ ≤ L := hlarge.le

/-- Positive half of Obstruction B: `impliedDeficitLogSq C` satisfies the explicit
`(log N)^(1/4) / (log log N)^(1/2)` lower bound (hence `ProfileSuperSubquarter θ` for ALL `θ > 0`). -/
theorem log_sq_implied_lower_bound {C : ℝ} (hC : 0 < C) :
    ProfileLogLogPower (impliedDeficitLogSq C) (1 / 2) ∧
    (∀ θ : ℝ, 0 < θ → ProfileSuperSubquarter (impliedDeficitLogSq C) θ) := by
  have hllp : ProfileLogLogPower (impliedDeficitLogSq C) (1 / 2) := by
    refine ⟨min 1 ((16 / C) ^ (1 / 4 : ℝ)), lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
    filter_upwards [impliedDeficitLogSq_spec hC,
      QuarterWall.tendsto_log_nat.eventually_gt_atTop 1,
      QuarterWall.tendsto_log_log_nat.eventually_ge_atTop 1] with N ⟨h2, heq⟩ hlogN hll
    exact log_sq_inversion_lower_pointwise hC h2 hlogN hll heq.ge
  exact ⟨hllp, fun _ hθ => QuarterWall.profile_superSubquarter_of_logLogPower hθ hllp⟩

/-- Positive inversion on Mathlib's verbatim `rothNumberNat`:
a terminal `C * L^4 * (log L)^2` bound implies `LogLogPowerQuarterBound (1/2)`,
which strictly dominates `SuperSubquarterBound θ` for ALL `θ > 0` (including `ManuscriptBound`)
and implies `AllSubquarterBounds`. -/
theorem log_sq_terminal_implies_logLog_inv_sqrt
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Real.log N ≤ C * (2 + QuarterWall.deficit N) ^ 4 * (Real.log (2 + QuarterWall.deficit N)) ^ 2) :
    LogLogPowerQuarterBound (1 / 2) ∧
    (∀ θ : ℝ, 0 < θ → SuperSubquarterBound θ) ∧
    AllSubquarterBounds := by
  obtain ⟨C, hC, hbound⟩ := h
  let c₀ : ℝ := min 1 ((16 / C) ^ (1 / 4 : ℝ))
  have hc₀ : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hgrow : Tendsto (fun N : ℕ => (Real.log N) ^ (1 / 4 : ℝ) / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
      atTop atTop := by
    -- `(log N)^(1/4) / (log log N)^(1/2) ≥ (log N)^(1/8)` eventually
    have hlim := (QuarterWall.tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      QuarterWall.tendsto_log_nat
    have hpow8 : Tendsto (fun N : ℕ => (Real.log N) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp QuarterWall.tendsto_log_nat
    refine tendsto_atTop_mono' atTop ?_ hpow8
    filter_upwards [QuarterWall.tendsto_log_nat.eventually_gt_atTop 1,
      QuarterWall.tendsto_log_log_nat.eventually_gt_atTop 0,
      hlim.eventually (Iio_mem_nhds zero_lt_one)] with N hl hll hsmall
    change Real.log (Real.log N) / (Real.log N) ^ (1 / 4 : ℝ) < 1 at hsmall
    have hl_pos : 0 < Real.log N := by linarith
    have hle1 : Real.log (Real.log N) ≤ (Real.log N) ^ (1 / 4 : ℝ) :=
      ((div_lt_one (Real.rpow_pos_of_pos hl_pos _)).mp hsmall).le
    have hsqrt := Real.rpow_le_rpow hll.le hle1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hl_pos.le] at hsqrt
    have hexp : (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 := by norm_num
    rw [hexp] at hsqrt
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hll _)]
    have hcomb : (Real.log N) ^ (1 / 8 : ℝ) * (Real.log N) ^ (1 / 8 : ℝ) = (Real.log N) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hl_pos]
      norm_num
    calc (Real.log N) ^ (1 / 8 : ℝ) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)
        ≤ (Real.log N) ^ (1 / 8 : ℝ) * (Real.log N) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hl_pos.le _)
      _ = (Real.log N) ^ (1 / 4 : ℝ) := hcomb
  have hllp : LogLogPowerQuarterBound (1 / 2) := by
    refine ⟨c₀ / 2, by positivity, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop 1,
      QuarterWall.tendsto_log_nat.eventually_gt_atTop 1,
      QuarterWall.tendsto_log_log_nat.eventually_ge_atTop 1,
      hgrow.eventually_ge_atTop (4 / c₀)] with N hN hpos hlogN hll hbig
    have h2 : 2 ≤ 2 + QuarterWall.deficit N := by linarith [QuarterWall.deficit_nonneg hpos]
    have hinv := log_sq_inversion_lower_pointwise hC h2 hlogN hll hN
    have h2_le : 2 ≤ (c₀ / 2) * ((Real.log N) ^ (1 / 4 : ℝ) / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
      have := (div_le_iff₀ hc₀).mp hbig
      linarith
    have hinv' : c₀ * ((Real.log N) ^ (1 / 4 : ℝ) / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) ≤
        2 + QuarterWall.deficit N := by
      convert hinv using 1
      ring
    have hfinal : (c₀ / 2) * ((Real.log N) ^ (1 / 4 : ℝ) / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) ≤
        QuarterWall.deficit N := by linarith
    convert hfinal using 1
    ring
  exact ⟨hllp, fun _ hθ => QuarterWall.superSubquarter_of_logLogPower hθ hllp,
    QuarterWall.allSubquarter_of_logLogPower hllp⟩

/-- **Obstruction B (Vanishing Ratio):**
The exact solution `L_implied(N)` of `C * L^4 * (log L)^2 = log N` satisfies
`L_implied(N) / (log N)^(1/4) → 0` as `N → ∞`. -/
theorem log_sq_implied_ratio_tendsto_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ => impliedDeficitLogSq C N / (Real.log N) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
  have hlogL : Tendsto (fun N : ℕ => Real.log (impliedDeficitLogSq C N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (impliedDeficitLogSq_tendsto_atTop hC)
  have hden : Tendsto (fun N : ℕ => (C * (Real.log (impliedDeficitLogSq C N)) ^ 2) ^ (1 / 4 : ℝ))
      atTop atTop := by
    have hsq : Tendsto (fun N : ℕ => (Real.log (impliedDeficitLogSq C N)) ^ 2) atTop atTop := by
      simpa only [Function.comp_def, Real.rpow_two] using
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hlogL
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (hsq.const_mul_atTop hC)
  have hinv_zero : Tendsto
      (fun N : ℕ => 1 / (C * (Real.log (impliedDeficitLogSq C N)) ^ 2) ^ (1 / 4 : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hinv_zero.congr' ?_
  filter_upwards [impliedDeficitLogSq_spec hC,
    QuarterWall.tendsto_log_nat.eventually_gt_atTop 0] with N ⟨h2, heq⟩ hlogN
  set L := impliedDeficitLogSq C N
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hfac_pos : 0 < C * (Real.log L) ^ 2 := by positivity
  have hrewrite : Real.log N = (C * (Real.log L) ^ 2) * L ^ 4 := by linarith
  have hpow : (Real.log N) ^ (1 / 4 : ℝ) = (C * (Real.log L) ^ 2) ^ (1 / 4 : ℝ) * L := by
    rw [hrewrite, Real.mul_rpow hfac_pos.le (by positivity),
      ← Real.rpow_natCast L 4, ← Real.rpow_mul hL_pos.le]
    norm_num
  rw [hpow]
  field_simp [(Real.rpow_pos_of_pos hfac_pos _).ne', hL_pos.ne']

/-- **Headline Obstruction B (`log_sq_bohr_obstruction_blocks_quarter_constant`)**:
For EVERY `C > 0` and EVERY constant `c > 0`, the exact implied deficit `L_implied(N)` of
`C * L^4 * (log L)^2 = log N` satisfies `L_implied(N) < c * (log N)^(1/4)` eventually,
and therefore fails `ProfileConstantQuarter`. Hence the `log^2 L` Bohr-radius loss alone
is an insurmountable wall to `ConstantQuarterBound` (`s = 1/4`). -/
theorem log_sq_bohr_obstruction_blocks_quarter_constant {C : ℝ} (hC : 0 < C) :
    (∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, impliedDeficitLogSq C N < c * (Real.log N) ^ (1 / 4 : ℝ)) ∧
    ¬ ProfileConstantQuarter (impliedDeficitLogSq C) := by
  have hstrict : ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop,
      impliedDeficitLogSq C N < c * (Real.log N) ^ (1 / 4 : ℝ) := by
    intro c hc
    have hlim := log_sq_implied_ratio_tendsto_zero hC
    filter_upwards [QuarterWall.tendsto_log_nat.eventually_gt_atTop 0,
      hlim.eventually (Iio_mem_nhds hc)] with N hlogN hsmall
    have hq_pos : 0 < (Real.log N) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogN _
    exact (div_lt_iff₀ hq_pos).mp hsmall
  refine ⟨hstrict, ?_⟩
  rintro ⟨c, hc, hbound⟩
  have hev : ∀ᶠ N : ℕ in atTop, False := by
    filter_upwards [hbound, hstrict c hc] with N hge hlt
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)

/-! ### Exact Sharp Reduction to `ConstantQuarterBound` on `rothNumberNat` -/

/-- Exact quartic terminal estimate (no `L^ε`, no `log^2 L`):
`log N ≤ C * (2 + deficit N)^4`. -/
def SharpQuarticTerminal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    Real.log N ≤ C * (2 + QuarterWall.deficit N) ^ 4

/-- `SharpQuarticTerminal` implies `ConstantQuarterBound` (`s = 1/4`) unconditionally
on Mathlib's verbatim `rothNumberNat`. -/
theorem constantQuarterBound_of_sharpQuarticTerminal (h : SharpQuarticTerminal) :
    ConstantQuarterBound := by
  obtain ⟨C, hC, hbound⟩ := h
  let U : ℝ := C ^ (1 / 4 : ℝ)
  have hU : 0 < U := Real.rpow_pos_of_pos hC _
  have hgrow : Tendsto (fun N : ℕ => (Real.log N) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp QuarterWall.tendsto_log_nat
  refine ⟨(2 * U)⁻¹, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1,
    hgrow.eventually_ge_atTop (4 * U)] with N hN hpos hlarge
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hpos)
  have hD : 0 ≤ 2 + QuarterWall.deficit N := by linarith [QuarterWall.deficit_nonneg hpos]
  have hpow := Real.rpow_le_rpow hlog hN (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast (2 + QuarterWall.deficit N) 4,
    ← Real.rpow_mul hD] at hpow
  norm_num at hpow
  have hdef : (2 * U)⁻¹ * (Real.log N) ^ (1 / 4 : ℝ) ≤ QuarterWall.deficit N := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2 * U)).2
    nlinarith [hlarge, hpow]
  rw [QuarterWall.roth_eq_exp_neg_deficit hpos]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply Real.exp_le_exp.2
  linarith

/-- Sharp quartic terminal accounting on a finite run `r : Run n`:
both `L^ε` and `log^2 L` are eliminated from `rank n * (1 + logRadius n)`. -/
structure SharpQuarticBounds {n : ℕ} (r : Run n) (L K logN : ℝ) : Prop where
  initial_defect : r.defect 0 ≤ L
  rank_times_width : r.rank n * (1 + r.logRadius n) ≤ K * L ^ 4
  terminal_count : logN ≤ K * L + K * (r.rank n * (1 + r.logRadius n))

/-- Existence of sharp quartic runs for Mathlib's verbatim `rothNumberNat`. -/
def SharpQuarticRuns : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, ∃ r : Run n,
    SharpQuarticBounds r (2 + QuarterWall.deficit N) K (Real.log N)

theorem sharpQuarticTerminal_of_sharpQuarticRuns (h : SharpQuarticRuns) :
    SharpQuarticTerminal := by
  obtain ⟨K, hK, hruns⟩ := h
  refine ⟨K + K ^ 2, by positivity, ?_⟩
  filter_upwards [hruns, eventually_ge_atTop 1] with N ⟨n, r, hr⟩ hpos
  set L := 2 + QuarterWall.deficit N
  have hL : 1 ≤ L := by linarith [QuarterWall.deficit_nonneg hpos]
  have hL_le_L4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  calc Real.log N
      ≤ K * L + K * (r.rank n * (1 + r.logRadius n)) := hr.terminal_count
    _ ≤ K * L ^ 4 + K * (K * L ^ 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hL_le_L4 (by linarith))
        (mul_le_mul_of_nonneg_left hr.rank_times_width (by linarith))
    _ = (K + K ^ 2) * L ^ 4 := by ring

/-- **Headline Sharp Reduction:** `SharpQuarticRuns` unconditionally implies
`ConstantQuarterBound` (`s = 1/4`) on Mathlib's verbatim `rothNumberNat`. -/
theorem constantQuarterBound_of_sharpQuarticRuns (h : SharpQuarticRuns) :
    ConstantQuarterBound :=
  constantQuarterBound_of_sharpQuarticTerminal (sharpQuarticTerminal_of_sharpQuarticRuns h)

/-! ### Route B1: Eliminating `log^2 L` per step (`SharpStepBounds`) -/

/-- Route B1: exact `O(L^2)` rank per unit gain AND `O(δ)` log-radius per step
(eliminating both `L^ε` and `log^2 L`). -/
structure SharpStepBounds {n : ℕ} (r : Run n) (L K δ logN : ℝ) : Prop where
  initial_defect : r.defect 0 ≤ L
  initial_rank : r.rank 0 ≤ K
  initial_width : 1 + r.logRadius 0 ≤ K
  gain_floor : ∀ i < n, δ ≤ r.gain i
  rank_step : ∀ i < n, r.rank (i + 1) ≤ r.rank i + (K * L ^ 2) * r.gain i
  radius_step : ∀ i < n, r.logRadius (i + 1) ≤ r.logRadius i + K * δ
  terminal_width_nonneg : 0 ≤ 1 + r.logRadius n
  terminal_count : logN ≤ K * L + K * (r.rank n * (1 + r.logRadius n))

def SharpStepRuns : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, ∃ r : Run n,
    SharpStepBounds r (2 + QuarterWall.deficit N) K δ (Real.log N)

theorem sharpQuarticBounds_of_sharpStepBounds {n : ℕ} {L K δ logN : ℝ}
    (r : Run n) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hr_nn : 0 ≤ r.rank n)
    (h : SharpStepBounds r L K δ logN) :
    SharpQuarticBounds r L (4 * K ^ 2) logN := by
  have hRank : r.rank n ≤ 2 * K * L ^ 3 := by
    have hr := terminal_rank_le r (by positivity : 0 ≤ K * L ^ 2) h.rank_step
    have hL3 : 1 ≤ L ^ 3 := by nlinarith
    calc r.rank n
        ≤ r.rank 0 + (K * L ^ 2) * r.defect 0 := hr
      _ ≤ K + (K * L ^ 2) * L := by
          gcongr
          · exact h.initial_rank
          · exact h.initial_defect
      _ = K + K * L ^ 3 := by ring
      _ ≤ 2 * K * L ^ 3 := by nlinarith
  have hWidth : 1 + r.logRadius n ≤ 2 * K * L := by
    have hr := terminal_radius_le r hδ (by positivity : 0 ≤ K * δ) h.gain_floor h.radius_step
    have hc : r.defect 0 / δ * (K * δ) = K * r.defect 0 := by field_simp [hδ.ne']
    rw [hc] at hr
    calc 1 + r.logRadius n
        ≤ (1 + r.logRadius 0) + K * r.defect 0 := by linarith
      _ ≤ K + K * L := by nlinarith [h.initial_width, h.initial_defect]
      _ ≤ 2 * K * L := by nlinarith
  have hProd : r.rank n * (1 + r.logRadius n) ≤ (4 * K ^ 2) * L ^ 4 := by
    have hmul := mul_le_mul hRank hWidth h.terminal_width_nonneg (by positivity)
    linarith
  have hK_le : K ≤ 4 * K ^ 2 := by nlinarith
  have hprod_nn : 0 ≤ r.rank n * (1 + r.logRadius n) := mul_nonneg hr_nn h.terminal_width_nonneg
  refine ⟨h.initial_defect, hProd, ?_⟩
  calc logN
      ≤ K * L + K * (r.rank n * (1 + r.logRadius n)) := h.terminal_count
    _ ≤ (4 * K ^ 2) * L + (4 * K ^ 2) * (r.rank n * (1 + r.logRadius n)) :=
      add_le_add (mul_le_mul_of_nonneg_right hK_le (by linarith))
        (mul_le_mul_of_nonneg_right hK_le hprod_nn)

/-! ### Route B2: Saving `log^2 L` in rank to pay for `log^2 L` in Bohr radius (`SubcubicRankBounds`) -/

/-- Auxiliary inequality: for every `L ≥ 2`, `1 < log (2 + L) ≤ L`. -/
theorem one_lt_log_two_add_le_self {L : ℝ} (hL : 2 ≤ L) :
    1 < Real.log (2 + L) ∧ Real.log (2 + L) ≤ L := by
  constructor
  · have he : Real.exp 1 < 2 + L := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlog
  · have hexp_half : 1 + L / 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2)
      linarith
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L / 2) hexp_half 2
    have hexp_sq : (Real.exp (L / 2)) ^ 2 = Real.exp L := by
      rw [pow_two, ← Real.exp_add]
      ring_nf
    rw [hexp_sq] at hsq
    have hpoly : 2 + L ≤ (1 + L / 2) ^ 2 := by nlinarith
    have hle := Real.log_le_log (by linarith : 0 < 2 + L) (hpoly.trans hsq)
    rwa [Real.log_exp] at hle

/-- Route B2: sub-quadratic rank cost `K * L^2 / (log(2+L))^2` per unit gain paired with
the full Bohr-radius step loss `K * δ * (log(2+L))^2`. The `(log(2+L))^2` factors cancel
identically in the terminal product `rank n * (1 + logRadius n)`. -/
structure SubcubicRankBounds {n : ℕ} (r : Run n) (L K δ logN : ℝ) : Prop where
  initial_defect : r.defect 0 ≤ L
  initial_rank : r.rank 0 ≤ K
  initial_width : 1 + r.logRadius 0 ≤ K
  gain_floor : ∀ i < n, δ ≤ r.gain i
  rank_step : ∀ i < n,
    r.rank (i + 1) ≤ r.rank i + (K * L ^ 2 / (Real.log (2 + L)) ^ 2) * r.gain i
  radius_step : ∀ i < n,
    r.logRadius (i + 1) ≤ r.logRadius i + K * δ * (Real.log (2 + L)) ^ 2
  terminal_width_nonneg : 0 ≤ 1 + r.logRadius n
  terminal_count : logN ≤ K * L + K * (r.rank n * (1 + r.logRadius n))

def SubcubicRankRuns : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, ∃ r : Run n,
    SubcubicRankBounds r (2 + QuarterWall.deficit N) K δ (Real.log N)

theorem quartic_of_sharpStepBounds {n : ℕ} {L K δ logN : ℝ}
    (r : Run n) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 < δ)
    (h : SharpStepBounds r L K δ logN) :
    logN ≤ (K + 4 * K ^ 3) * L ^ 4 := by
  have hRank : r.rank n ≤ 2 * K * L ^ 3 := by
    have hr := terminal_rank_le r (by positivity : 0 ≤ K * L ^ 2) h.rank_step
    have hL3 : 1 ≤ L ^ 3 := by nlinarith
    calc r.rank n
        ≤ r.rank 0 + (K * L ^ 2) * r.defect 0 := hr
      _ ≤ K + (K * L ^ 2) * L := by
          gcongr
          · exact h.initial_rank
          · exact h.initial_defect
      _ = K + K * L ^ 3 := by ring
      _ ≤ 2 * K * L ^ 3 := by nlinarith
  have hWidth : 1 + r.logRadius n ≤ 2 * K * L := by
    have hr := terminal_radius_le r hδ (by positivity : 0 ≤ K * δ) h.gain_floor h.radius_step
    have hc : r.defect 0 / δ * (K * δ) = K * r.defect 0 := by field_simp [hδ.ne']
    rw [hc] at hr
    calc 1 + r.logRadius n
        ≤ (1 + r.logRadius 0) + K * r.defect 0 := by linarith
      _ ≤ K + K * L := by nlinarith [h.initial_width, h.initial_defect]
      _ ≤ 2 * K * L := by nlinarith
  have hProd : r.rank n * (1 + r.logRadius n) ≤ 4 * K ^ 2 * L ^ 4 := by
    have hmul := mul_le_mul hRank hWidth h.terminal_width_nonneg (by positivity)
    linarith
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  calc logN
      ≤ K * L + K * (r.rank n * (1 + r.logRadius n)) := h.terminal_count
    _ ≤ K * L ^ 4 + K * (4 * K ^ 2 * L ^ 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hL4 (by linarith))
        (mul_le_mul_of_nonneg_left hProd (by linarith))
    _ = (K + 4 * K ^ 3) * L ^ 4 := by ring

theorem quartic_of_subcubicRankBounds {n : ℕ} {L K δ logN : ℝ}
    (r : Run n) (hL : 2 ≤ L) (hK : 1 ≤ K) (hδ : 0 < δ)
    (h : SubcubicRankBounds r L K δ logN) :
    logN ≤ (K + 4 * K ^ 3) * L ^ 4 := by
  obtain ⟨hlog_gt1, hlog_le_L⟩ := one_lt_log_two_add_le_self hL
  have hlog_pos : 0 < Real.log (2 + L) := by linarith
  have hlogsq_pos : 0 < (Real.log (2 + L)) ^ 2 := sq_pos_of_pos hlog_pos
  have hlogsq_ge1 : 1 ≤ (Real.log (2 + L)) ^ 2 := by nlinarith
  have hlogsq_le_L3 : (Real.log (2 + L)) ^ 2 ≤ L ^ 3 := by
    have hsq : (Real.log (2 + L)) ^ 2 ≤ L ^ 2 := by nlinarith
    have hL23 : L ^ 2 ≤ L ^ 3 := by nlinarith
    linarith
  have hRank : r.rank n ≤ 2 * K * L ^ 3 / (Real.log (2 + L)) ^ 2 := by
    have hr := terminal_rank_le r (by positivity : 0 ≤ K * L ^ 2 / (Real.log (2 + L)) ^ 2)
      h.rank_step
    have hK_le : K ≤ K * L ^ 3 / (Real.log (2 + L)) ^ 2 := by
      rw [le_div_iff₀ hlogsq_pos]
      nlinarith
    calc r.rank n
        ≤ r.rank 0 + (K * L ^ 2 / (Real.log (2 + L)) ^ 2) * r.defect 0 := hr
      _ ≤ K + (K * L ^ 2 / (Real.log (2 + L)) ^ 2) * L := by
          gcongr
          · exact h.initial_rank
          · exact h.initial_defect
      _ = K + K * L ^ 3 / (Real.log (2 + L)) ^ 2 := by ring
      _ ≤ K * L ^ 3 / (Real.log (2 + L)) ^ 2 + K * L ^ 3 / (Real.log (2 + L)) ^ 2 := by linarith
      _ = 2 * K * L ^ 3 / (Real.log (2 + L)) ^ 2 := by ring
  have hWidth : 1 + r.logRadius n ≤ 2 * K * L * (Real.log (2 + L)) ^ 2 := by
    have hr := terminal_radius_le r hδ (by positivity : 0 ≤ K * δ * (Real.log (2 + L)) ^ 2)
      h.gain_floor h.radius_step
    have hc : r.defect 0 / δ * (K * δ * (Real.log (2 + L)) ^ 2) =
        K * (Real.log (2 + L)) ^ 2 * r.defect 0 := by
      field_simp [hδ.ne']
    rw [hc] at hr
    have h1_le : 1 ≤ L * (Real.log (2 + L)) ^ 2 := by nlinarith
    have hK_le : K ≤ K * L * (Real.log (2 + L)) ^ 2 := by nlinarith
    calc 1 + r.logRadius n
        ≤ (1 + r.logRadius 0) + K * (Real.log (2 + L)) ^ 2 * r.defect 0 := by linarith
      _ ≤ K + K * (Real.log (2 + L)) ^ 2 * L := by
          gcongr
          · exact h.initial_width
          · exact h.initial_defect
      _ = K + K * L * (Real.log (2 + L)) ^ 2 := by ring
      _ ≤ 2 * K * L * (Real.log (2 + L)) ^ 2 := by linarith
  have hProd : r.rank n * (1 + r.logRadius n) ≤ 4 * K ^ 2 * L ^ 4 := by
    have hmul := mul_le_mul hRank hWidth h.terminal_width_nonneg (by positivity)
    have hcancel : (2 * K * L ^ 3 / (Real.log (2 + L)) ^ 2) *
        (2 * K * L * (Real.log (2 + L)) ^ 2) = 4 * K ^ 2 * L ^ 4 := by
      field_simp [hlogsq_pos.ne']
      ring
    linarith
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc logN
      ≤ K * L + K * (r.rank n * (1 + r.logRadius n)) := h.terminal_count
    _ ≤ K * L ^ 4 + K * (4 * K ^ 2 * L ^ 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hL4 (by linarith))
        (mul_le_mul_of_nonneg_left hProd (by linarith))
    _ = (K + 4 * K ^ 3) * L ^ 4 := by ring

/-- Route B1 implies `ConstantQuarterBound` unconditionally on `rothNumberNat`. -/
theorem constantQuarterBound_of_sharpStepRuns (h : SharpStepRuns) :
    ConstantQuarterBound := by
  obtain ⟨K, hK, δ, hδ, hruns⟩ := h
  apply constantQuarterBound_of_sharpQuarticTerminal
  refine ⟨K + 4 * K ^ 3, by positivity, ?_⟩
  filter_upwards [hruns, eventually_ge_atTop 1] with N ⟨n, r, hr⟩ hpos
  have hL : 1 ≤ 2 + QuarterWall.deficit N := by linarith [QuarterWall.deficit_nonneg hpos]
  exact quartic_of_sharpStepBounds r hL hK hδ hr

/-- Route B2 implies `ConstantQuarterBound` unconditionally on `rothNumberNat`. -/
theorem constantQuarterBound_of_subcubicRankRuns (h : SubcubicRankRuns) :
    ConstantQuarterBound := by
  obtain ⟨K, hK, δ, hδ, hruns⟩ := h
  apply constantQuarterBound_of_sharpQuarticTerminal
  refine ⟨K + 4 * K ^ 3, by positivity, ?_⟩
  filter_upwards [hruns, eventually_ge_atTop 1] with N ⟨n, r, hr⟩ hpos
  have hL : 2 ≤ 2 + QuarterWall.deficit N := by linarith [QuarterWall.deficit_nonneg hpos]
  exact quartic_of_subcubicRankBounds r hL hK hδ hr

/-- Combined Headline Reduction: EITHER Route B1 (`SharpStepRuns`) OR Route B2
(`SubcubicRankRuns`) unconditionally implies `ConstantQuarterBound` (`s = 1/4`)
on Mathlib's verbatim `rothNumberNat`. -/
theorem constantQuarterBound_of_routeB1_or_routeB2 (h : SharpStepRuns ∨ SubcubicRankRuns) :
    ConstantQuarterBound :=
  h.elim constantQuarterBound_of_sharpStepRuns constantQuarterBound_of_subcubicRankRuns

end QuarterWall.ObstructionB
