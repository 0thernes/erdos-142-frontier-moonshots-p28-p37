module

public import MORQ71Mathlib.Basic
public import MORQ71Mathlib.LogDensityOne

/-!
# Sharp Every-`n` MOR Q7.1 Reductions and Container Bridges (`MORQ71Mathlib.EveryNReduction`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Formalizes the sharp every-`n` Morris–Ortega–Rué Question 7.1 asymptotic (`MORQ71EveryN`) on
Mathlib's verbatim `rothNumberNat` and `I3`, and proves:
- **Headline Theorem 4 (`mor_q71_of_same_scale_containers`)**: same-scale containers bypass scale
  regularity and imply `MORQ71EveryN` unconditionally.
- **Headline Theorem 5 (`mor_q71_of_coarse_containers_and_regularity`)**: coarse-scale containers
  at sub-scale `m(n)` together with `ScaleRegularity m` imply `SameScaleContainers` and hence
  `MORQ71EveryN`.
- **Headline Theorem 6 (`mor_q71_coarse_container_limit_on_good_scales`)**: along any subsequence
  `n_j → ∞` satisfying scale regularity, coarse-scale containers already yield
  `log_2(I_3(n_j)) / r_3(n_j) → 1`.
- **Bridging Theorem (`mor_q71_exists_good_dyadic_subseq_of_coarse_containers`)**: combining
  `LogDensityOne` (via Mathlib's `Behrend.roth_lower_bound`) with Headline Theorem 6 extracts an
  explicit dyadic subsequence `2^(a_k + s) → ∞` on which `CoarseScaleContainers` alone implies
  `log_2(I_3) / r_3 → 1`.
- **Headline Theorem 7 (`uniform_doubling_worst_case_overhead` & `donahue_160_137_overhead`)**:
  any uniform doubling floor `p * r_3(M) ≤ q * r_3(2 * M)` yields the unconditional worst-case
  every-`m` scale-ratio bound `(2^s * r_3(m)) / r_3(2^s * m) ≤ (2q/p)^s` and the every-`m`
  exponent ceiling `log_2(I_3(2^s * m)) / r_3(2^s * m) ≤ (2q/p)^s + ε` without assuming scale
  regularity.
-/

@[expose] public section

namespace MORQ71

open Finset Filter Topology

/-- Every-`n` Morris–Ortega–Rué Question 7.1 for `k = 3`:
`log_2(I_3(n)) / r_3(n) → 1` as `n → ∞`. -/
def MORQ71EveryN : Prop :=
  Tendsto (fun n : ℕ => Real.logb 2 (I3 n) / (rothNumberNat n : ℝ)) atTop (nhds 1)

/-- Same-scale container hypothesis: for every `ε > 0`, eventually `indep3Finset n` is covered by
at most `2^(ε * r_3(n))` containers, each of cardinality at most `(1 + ε) * r_3(n)`. -/
def SameScaleContainers : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Finset ℕ),
      (∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c) ∧
      (C.card : ℝ) ≤ (2 : ℝ) ^ (ε * (rothNumberNat n : ℝ)) ∧
      (∀ c ∈ C, (c.card : ℝ) ≤ (1 + ε) * (rothNumberNat n : ℝ))

/-- Coarse-scale container hypothesis at sub-scale `m(n)`: container count `≤ 2^(ε * r_3(n))` and
container size `≤ (n / m(n)) * r_3(m(n)) + ε * r_3(n)`. -/
def CoarseScaleContainers (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Finset ℕ),
      (∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c) ∧
      (C.card : ℝ) ≤ (2 : ℝ) ^ (ε * (rothNumberNat n : ℝ)) ∧
      (∀ c ∈ C, (c.card : ℝ) ≤ ((n / m n : ℕ) : ℝ) * (rothNumberNat (m n) : ℝ) +
        ε * (rothNumberNat n : ℝ))

/-- Global scale regularity at sub-scale `m(n)`:
`((n / m(n)) * r_3(m(n))) / r_3(n) → 1` as `n → ∞`. -/
def ScaleRegularity (m : ℕ → ℕ) : Prop :=
  Tendsto
    (fun n : ℕ => ((n / m n : ℕ) : ℝ) * (rothNumberNat (m n) : ℝ) / (rothNumberNat n : ℝ))
    atTop (nhds 1)

/-- Normalized container-cover ceiling: if `C` covers `indep3Finset n` with `|C| ≤ 2^(α * r_3(n))`
and every container has size `≤ β`, then `log_2(I_3(n)) / r_3(n) ≤ α + β / r_3(n)`. -/
theorem logb_I3_div_le_of_container {n : ℕ} (hn : 1 ≤ n) {C : Finset (Finset ℕ)} {α β : ℝ}
    (hcov : ∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c)
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ (α * (rothNumberNat n : ℝ)))
    (hcard : ∀ c ∈ C, (c.card : ℝ) ≤ β) :
    Real.logb 2 (I3 n) / (rothNumberNat n : ℝ) ≤ α + β / (rothNumberNat n : ℝ) := by
  obtain ⟨c₀, hc₀, _⟩ := hcov ∅ (empty_mem_indep3Finset n)
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨c₀, hc₀⟩)
  have hrpos : (0 : ℝ) < (rothNumberNat n : ℝ) := rothNumberNat_pos_real hn
  have hlogC : Real.logb 2 (C.card : ℝ) ≤ α * (rothNumberNat n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hCpos hC
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
    exact h1
  have hlogI := container_cover_logb_I3_upper hcov hcard
  have hsum : Real.logb 2 (I3 n) ≤ α * (rothNumberNat n : ℝ) + β := by linarith
  have hdiv : Real.logb 2 (I3 n) / (rothNumberNat n : ℝ) ≤
      (α * (rothNumberNat n : ℝ) + β) / (rothNumberNat n : ℝ) :=
    div_le_div_of_nonneg_right hsum hrpos.le
  refine hdiv.trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hrpos.ne']

/-- Whenever `k ∣ n` and `n ≥ 1`, subadditivity guarantees the scale ratio is at least `1`. -/
theorem one_le_scale_ratio_of_dvd {n k : ℕ} (hn : 1 ≤ n) (hdvd : k ∣ n) :
    1 ≤ ((n / k : ℕ) : ℝ) * (rothNumberNat k : ℝ) / (rothNumberNat n : ℝ) := by
  have hrpos : (0 : ℝ) < (rothNumberNat n : ℝ) := rothNumberNat_pos_real hn
  rw [one_le_div hrpos]
  have hmul : rothNumberNat n ≤ (n / k) * rothNumberNat k := by
    have hEq : (n / k) * k = n := Nat.div_mul_cancel hdvd
    calc
      rothNumberNat n = rothNumberNat ((n / k) * k) := by rw [hEq]
      _ ≤ (n / k) * rothNumberNat k := rothNumberNat_mul_le (n / k) k
  exact_mod_cast hmul

/-- **Headline Theorem 4 (`mor_q71_of_same_scale_containers`)**:
Same-scale containers bypass scale regularity completely and imply every-`n` MOR Q7.1. -/
theorem mor_q71_of_same_scale_containers (hSame : SameScaleContainers) : MORQ71EveryN := by
  rw [MORQ71EveryN, tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (one_le_logb_I3_div_rothNumberNat hn)
  · let ε : ℝ := (b - 1) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_ge_atTop 1, hSame ε hε] with n hn ⟨C, hcov, hC, hcard⟩
    have hrpos : (0 : ℝ) < (rothNumberNat n : ℝ) := rothNumberNat_pos_real hn
    have hbd := logb_I3_div_le_of_container hn hcov hC hcard
    rw [mul_div_cancel_right₀ _ hrpos.ne'] at hbd
    dsimp [ε] at hbd
    linarith

/-- Coarse-scale containers combined with scale regularity upgrade directly to same-scale
containers. -/
theorem same_scale_containers_of_coarse_and_regularity {m : ℕ → ℕ}
    (hC : CoarseScaleContainers m) (hReg : ScaleRegularity m) :
    SameScaleContainers := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hReg_ev : ∀ᶠ n : ℕ in atTop,
      ((n / m n : ℕ) : ℝ) * (rothNumberNat (m n) : ℝ) / (rothNumberNat n : ℝ) < 1 + ε / 2 :=
    hReg.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2))
  filter_upwards [eventually_ge_atTop 1, hC (ε / 2) hε2, hReg_ev] with n hn ⟨C, hcov, hcardC, hsz⟩ hrat
  have hrpos : (0 : ℝ) < (rothNumberNat n : ℝ) := rothNumberNat_pos_real hn
  refine ⟨C, hcov, ?_, ?_⟩
  · refine hcardC.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
  · intro c hc
    have hQ : ((n / m n : ℕ) : ℝ) * (rothNumberNat (m n) : ℝ) <
        (1 + ε / 2) * (rothNumberNat n : ℝ) := (div_lt_iff₀ hrpos).1 hrat
    have hc' := hsz c hc
    linarith

/-- **Headline Theorem 5 (`mor_q71_of_coarse_containers_and_regularity`)**:
Coarse-scale containers at sub-scale `m(n)` together with global `ScaleRegularity m` imply
every-`n` MOR Q7.1. -/
theorem mor_q71_of_coarse_containers_and_regularity {m : ℕ → ℕ}
    (hC : CoarseScaleContainers m) (hReg : ScaleRegularity m) :
    MORQ71EveryN :=
  mor_q71_of_same_scale_containers (same_scale_containers_of_coarse_and_regularity hC hReg)

/-- **Headline Theorem 6 (`mor_q71_coarse_container_limit_on_good_scales`)**:
Along any diverging subsequence `n_j → ∞` where scale regularity holds for `m(n_j)`,
coarse-scale containers already force `log_2(I_3(n_j)) / r_3(n_j) → 1`. -/
theorem mor_q71_coarse_container_limit_on_good_scales {m n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hC : CoarseScaleContainers m)
    (hReg : Tendsto
      (fun j : ℕ => ((n j / m (n j) : ℕ) : ℝ) * (rothNumberNat (m (n j)) : ℝ) /
        (rothNumberNat (n j) : ℝ))
      atTop (nhds 1)) :
    Tendsto (fun j : ℕ => Real.logb 2 (I3 (n j)) / (rothNumberNat (n j) : ℝ))
      atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact ha.trans_le (one_le_logb_I3_div_rothNumberNat hj)
  · let ε : ℝ := (b - 1) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hReg_ev : ∀ᶠ j : ℕ in atTop,
        ((n j / m (n j) : ℕ) : ℝ) * (rothNumberNat (m (n j)) : ℝ) /
          (rothNumberNat (n j) : ℝ) < 1 + ε :=
      hReg.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hn.eventually (hC ε hε), hReg_ev] with
      j hj ⟨C, hcov, hcardC, hsz⟩ hrat
    have hrpos : (0 : ℝ) < (rothNumberNat (n j) : ℝ) := rothNumberNat_pos_real hj
    have hbd := logb_I3_div_le_of_container hj hcov hcardC hsz
    rw [add_div, mul_div_cancel_right₀ _ hrpos.ne'] at hbd
    dsimp [ε] at hbd hrat
    linarith

/-- End-to-end bridge connecting `LogDensityOne` (powered by Mathlib's `Behrend.roth_lower_bound`)
to `mor_q71_coarse_container_limit_on_good_scales`: for any fixed dyadic jump `s : ℕ`,
`CoarseScaleContainers (fun N => N / 2 ^ s)` alone unconditionally yields an explicit diverging
dyadic subsequence `2 ^ (a k + s)` along which `log_2(I_3) / r_3 → 1`. -/
theorem mor_q71_exists_good_dyadic_subseq_of_coarse_containers (s : ℕ)
    (hC : CoarseScaleContainers (fun N => N / 2 ^ s)) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧
      Tendsto (fun k : ℕ =>
          Real.logb 2 (I3 (2 ^ (a k + s))) / (rothNumberNat (2 ^ (a k + s)) : ℝ))
        atTop (nhds 1) := by
  have hex : ∀ k : ℕ, ∃ a ≥ k, ¬ isBadWindow rothNumberNat (1 / ((k : ℝ) + 2)) s a := by
    intro k
    have hε0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hε2 : (1 / ((k : ℝ) + 2) : ℝ) < 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith
    exact exists_good_dyadic_window hε0 hε2 s k
  choose a ha_ge ha_good using hex
  have ha_top : Tendsto a atTop atTop := tendsto_atTop_mono ha_ge tendsto_id
  refine ⟨a, ha_top, ?_⟩
  let n : ℕ → ℕ := fun k => 2 ^ (a k + s)
  let m : ℕ → ℕ := fun N => N / 2 ^ s
  have hn_top : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) ha_top
    exact (Nat.le_add_right (a k) s).trans (Nat.lt_two_pow_self.le)
  have hReg : Tendsto
      (fun k : ℕ => ((n k / m (n k) : ℕ) : ℝ) * (rothNumberNat (m (n k)) : ℝ) /
        (rothNumberNat (n k) : ℝ))
      atTop (nhds 1) := by
    have hsimp : ∀ k : ℕ,
        ((n k / m (n k) : ℕ) : ℝ) * (rothNumberNat (m (n k)) : ℝ) / (rothNumberNat (n k) : ℝ) =
        ((2 ^ s : ℕ) : ℝ) * (rothNumberNat (2 ^ (a k)) : ℝ) /
          (rothNumberNat (2 ^ (a k + s)) : ℝ) := by
      intro k
      have hm_eq : m (n k) = 2 ^ (a k) := by
        dsimp [m, n]
        rw [pow_add]
        exact Nat.mul_div_cancel _ (by positivity)
      have hq_eq : n k / m (n k) = 2 ^ s := by
        rw [hm_eq]
        dsimp [n]
        rw [pow_add]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rw [hq_eq, hm_eq]
    simp_rw [hsimp]
    have hupper : Tendsto (fun k : ℕ => (2 / (2 - 1 / ((k : ℝ) + 2))) ^ s) atTop (nhds 1) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hden : Tendsto (fun k : ℕ => (2 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 2) := by
        simpa using tendsto_const_nhds.sub hinv
      have hquot : Tendsto (fun k : ℕ => (2 : ℝ) / (2 - 1 / ((k : ℝ) + 2))) atTop (nhds 1) := by
        have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / (2 - 1 / ((k : ℝ) + 2))) atTop (nhds ((2 : ℝ) / 2)) :=
          tendsto_const_nhds.div hden (by norm_num : (2 : ℝ) ≠ 0)
        simpa using h1
      simpa using hquot.pow s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      have hdvd : 2 ^ (a k) ∣ 2 ^ (a k + s) := ⟨2 ^ s, by rw [pow_add]⟩
      have h1 := one_le_scale_ratio_of_dvd (Nat.one_le_pow _ _ (by norm_num)) hdvd
      have hdiv_eq : 2 ^ (a k + s) / 2 ^ (a k) = 2 ^ s := by
        rw [pow_add]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rwa [hdiv_eq] at h1
    · refine Eventually.of_forall fun k => ?_
      have hε2 : (1 / ((k : ℝ) + 2) : ℝ) < 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      exact good_window_scale_ratio_le hε2 (ha_good k)
  exact mor_q71_coarse_container_limit_on_good_scales hn_top hC hReg

/-- Iterated uniform doubling lower bound across `s` dyadic steps. -/
theorem uniform_doubling_iterated {p q : ℕ}
    (hdbl : ∀ M : ℕ, p * rothNumberNat M ≤ q * rothNumberNat (2 * M)) (s m : ℕ) :
    p ^ s * rothNumberNat m ≤ q ^ s * rothNumberNat (2 ^ s * m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := hdbl (2 ^ s * m)
    have h2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by rw [pow_succ']; ring
    rw [h2, pow_succ', pow_succ']
    calc
      p * p ^ s * rothNumberNat m = p * (p ^ s * rothNumberNat m) := by ring
      _ ≤ p * (q ^ s * rothNumberNat (2 ^ s * m)) := Nat.mul_le_mul_left p ih
      _ = q ^ s * (p * rothNumberNat (2 ^ s * m)) := by ring
      _ ≤ q ^ s * (q * rothNumberNat (2 * (2 ^ s * m))) := Nat.mul_le_mul_left (q ^ s) hstep
      _ = q * q ^ s * rothNumberNat (2 * (2 ^ s * m)) := by ring

/-- Unconditional worst-case coarse-to-fine scale-ratio ceiling from a uniform doubling law
`p * r_3(M) ≤ q * r_3(2 * M)`: holds for EVERY `m ≥ 1` and every `s : ℕ`. -/
theorem uniform_doubling_scale_ratio_bound {p q : ℕ} (hp : 0 < p)
    (hdbl : ∀ M : ℕ, p * rothNumberNat M ≤ q * rothNumberNat (2 * M)) (s : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ s : ℕ) : ℝ) * (rothNumberNat m : ℝ) / (rothNumberNat (2 ^ s * m) : ℝ) ≤
      (2 * (q : ℝ) / (p : ℝ)) ^ s := by
  have h1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (Nat.pow_pos (by norm_num)) hm
  have hrpos : (0 : ℝ) < (rothNumberNat (2 ^ s * m) : ℝ) := rothNumberNat_pos_real h1
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hppow_pos : (0 : ℝ) < (p : ℝ) ^ s := pow_pos hppos s
  have hiter : (p : ℝ) ^ s * (rothNumberNat m : ℝ) ≤
      (q : ℝ) ^ s * (rothNumberNat (2 ^ s * m) : ℝ) := by
    exact_mod_cast uniform_doubling_iterated hdbl s m
  rw [div_le_iff₀ hrpos, div_pow, mul_pow, ← mul_div_right_comm, le_div_iff₀ hppow_pos]
  push_cast
  have hmul : (2 : ℝ) ^ s * ((p : ℝ) ^ s * (rothNumberNat m : ℝ)) ≤
      (2 : ℝ) ^ s * ((q : ℝ) ^ s * (rothNumberNat (2 ^ s * m) : ℝ)) :=
    mul_le_mul_of_nonneg_left hiter (by positivity)
  linarith

/-- **Headline Theorem 7 (`uniform_doubling_worst_case_overhead`)**:
Without assuming scale regularity, a uniform doubling law `p * r_3(M) ≤ q * r_3(2 * M)` coupled
with `CoarseScaleContainers (fun N => N / 2 ^ s)` proves an explicit uniform worst-case every-`m`
exponent ceiling `log_2(I_3(2^s * m)) / r_3(2^s * m) ≤ (2q/p)^s + ε`. -/
theorem uniform_doubling_worst_case_overhead {p q : ℕ} (hp : 0 < p)
    (hdbl : ∀ M : ℕ, p * rothNumberNat M ≤ q * rothNumberNat (2 * M)) (s : ℕ)
    (hC : CoarseScaleContainers (fun N => N / 2 ^ s)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      Real.logb 2 (I3 (2 ^ s * m)) / (rothNumberNat (2 ^ s * m) : ℝ) ≤
        (2 * (q : ℝ) / (p : ℝ)) ^ s + ε := by
  intro ε hε
  let mfn : ℕ → ℕ := fun N => N / 2 ^ s
  have hseq : Tendsto (fun m : ℕ => 2 ^ s * m) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left m (Nat.pow_pos (by norm_num))
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_ge_atTop 1, hseq.eventually (hC (ε / 2) hε2)] with
    m hm ⟨C, hcov, hcardC, hsz⟩
  have h1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (Nat.pow_pos (by norm_num)) hm
  have hrpos : (0 : ℝ) < (rothNumberNat (2 ^ s * m) : ℝ) := rothNumberNat_pos_real h1
  have hbd := logb_I3_div_le_of_container h1 hcov hcardC hsz
  have hm_eq : 2 ^ s * m / 2 ^ s = m := Nat.mul_div_cancel_left m (Nat.pow_pos (by norm_num))
  have hq_eq : 2 ^ s * m / m = 2 ^ s := Nat.mul_div_cancel (2 ^ s) hm
  rw [hm_eq, hq_eq, add_div, mul_div_cancel_right₀ _ hrpos.ne'] at hbd
  have hrat := uniform_doubling_scale_ratio_bound hp hdbl s hm
  linarith

/-- Explicit instantiation of Headline Theorem 7 for Donahue's uniform doubling ratio `160/137`:
gives worst-case exponent ceiling `(137 / 80)^s + ε` across `s` dyadic steps without assuming
scale regularity. -/
theorem donahue_160_137_overhead
    (hdbl : ∀ M : ℕ, 160 * rothNumberNat M ≤ 137 * rothNumberNat (2 * M)) (s : ℕ)
    (hC : CoarseScaleContainers (fun N => N / 2 ^ s)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      Real.logb 2 (I3 (2 ^ s * m)) / (rothNumberNat (2 ^ s * m) : ℝ) ≤
        (137 / 80 : ℝ) ^ s + ε := by
  have h := uniform_doubling_worst_case_overhead (p := 160) (q := 137) (by norm_num) hdbl s hC
  have heq : (2 * (137 : ℝ) / (160 : ℝ)) = (137 / 80 : ℝ) := by norm_num
  simpa [heq] using h

end MORQ71
