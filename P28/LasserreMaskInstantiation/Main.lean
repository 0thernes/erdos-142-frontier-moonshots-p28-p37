import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic
import LasserreUniversalBarrier
import Absorption
import UnconditionalLasserre.Constants
import UnconditionalLasserre.MainBarrier
import LasserreMaskInstantiation.RationalPanels
import LasserreMaskInstantiation.Bridge

namespace LasserreMaskInstantiation

open scoped BigOperators
open LasserreUniversalBarrier
open LasserreMask
open UnconditionalLasserre

/-!
# Direct, Loophole-Free Instantiation of `LasserreMask.Expansion` and `LasserreMask.order_three`

Constructs the genuine Fourier-mixture `LasserreMask.Expansion` certificate uniformly for
ALL `r ≥ 1`, `k ≥ 3`, `N ≥ 1`, with:
- `Q = scale * quadLasserre r N μ_unmasked (active 3 v)` (exact scaled unmasked reference form;
  for `k = 3`, `active 3 v = v`, so `Q = scale * quadLasserre r N μ_unmasked v` literally!)
- `terms = panelTerms r` indexing the overlap-size panels `(s, m, l)` with `s ≤ r, s + m ≤ r, s + l ≤ r`
- `e (s, m, l) = -scale * D * panelTerm_rat(s, m, l)` (exact integer-scaled negative crossing errors)
- `A (s, m, l)` and `B (s, m, l)`: exact integer-scaled Fourier-Parseval energies from
  `lemma_extract_kernel` (`d^s * A ≤ Q`) and `lemma_gain` (`d^(s+1) * B ≤ Q`)!

## Headline Theorems
1. `lasserreMask_expansion_all_orders`: Uniformly for all `r ≥ 1, k ≥ 3, N ≥ 1`, constructs
   genuine `GenuineExpansionWitness` / `LasserreMask.Expansion` and discharges
   `LasserreUniversalBarrier.FeasibleLasserrePos r k N D μ` via verbatim `LasserreMask.feasible_of_expansion`.
2. `lasserreMask_order_three_instantiated`: Direct instantiation of verbatim `LasserreMask.order_three`
   at `r = 3, k = 3` for ALL `N ≥ 1`.
3. `expansion_nontrivial_errors`: Concrete anti-loophole witness at `r = 3, k = 3, N = 3`,
   `v([0]) = 1, v([1, 2]) = 1`, proving `sumList (panelTerms 3) w.e < 0` (hence `≠ 0`),
   `w.e (0, 1, 2) < 0`, and `w.e (0, 2, 1) < 0`.
-/

section PanelIndex

/-- Finite list of all overlap panels `(s, m, l)` with `s ≤ r`, `s + m ≤ r`, `s + l ≤ r`. -/
def panelTerms (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (r + 1)).flatMap (fun s =>
    (List.range (r + 1 - s)).flatMap (fun m =>
      (List.range (r + 1 - s)).map (fun l => (s, m, l))))

/-- Uniform per-panel cost function `cost (s, m, l) = panelCost r`. -/
def panelCostFn (r : ℕ) : (ℕ × ℕ × ℕ) → ℤ :=
  fun _ => (panelCost r : ℤ)

/-- Overlap-size exponent `s (s, m, l) = s`. -/
def panelOverlap : (ℕ × ℕ × ℕ) → ℕ :=
  fun i => i.1

lemma mem_panelTerms_iff {r : ℕ} {i : ℕ × ℕ × ℕ} :
    i ∈ panelTerms r ↔ i.1 ≤ r ∧ i.1 + i.2.1 ≤ r ∧ i.1 + i.2.2 ≤ r := by
  rcases i with ⟨s, m, l⟩
  simp only [panelTerms, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', m', hm', l', hl', rfl, rfl, rfl⟩
    omega
  · rintro ⟨hs, hsm, hsl⟩
    exact ⟨s, by omega, m, by omega, l, by omega, rfl, rfl, rfl⟩

lemma sumList_range_cast (n : ℕ) (f : ℕ → ℤ) :
    (sumList (List.range n) f : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumList]
  | succ k ih =>
    rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero,
        Int.cast_add, ih, Finset.sum_range_succ]

lemma sumList_panelTerms_cast (r : ℕ) (f : ℕ × ℕ × ℕ → ℤ) :
    (sumList (panelTerms r) f : ℝ) =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s), (f (s, m, l) : ℝ) := by
  unfold panelTerms
  rw [sumList_flatMap, sumList_range_cast]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumList_flatMap, sumList_range_cast]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [sumList_map, sumList_range_cast]

lemma panelTerms_length_le (r : ℕ) : (panelTerms r).length ≤ (r + 1) ^ 3 := by
  have h1 : ((panelTerms r).length : ℝ) =
      ∑ s ∈ Finset.range (r + 1), ∑ _m ∈ Finset.range (r + 1 - s), ∑ _l ∈ Finset.range (r + 1 - s), (1 : ℝ) := by
    have hsum := sumList_panelTerms_cast r (fun _ => (1 : ℤ))
    rw [sumList_const, Int.mul_one] at hsum
    simpa using hsum
  have hle : ((panelTerms r).length : ℝ) ≤ ((r + 1) ^ 3 : ℝ) := by
    rw [h1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hterm : ∀ s ∈ Finset.range (r + 1),
        ((r + 1 - s : ℕ) : ℝ) * ((r + 1 - s : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      intro s _
      have hsub : ((r + 1 - s : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (r + 1) s
      exact mul_le_mul hsub hsub (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ∑ s ∈ Finset.range (r + 1), ((r + 1 - s : ℕ) : ℝ) * ((r + 1 - s : ℕ) : ℝ)
        ≤ ∑ _s ∈ Finset.range (r + 1), ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((r + 1) ^ 3 : ℝ) := by simp; ring
  exact_mod_cast hle

lemma panelCostFn_nonneg (r : ℕ) : ∀ i ∈ panelTerms r, 0 ≤ panelCostFn r i := by
  intro i _
  unfold panelCostFn
  exact Int.natCast_nonneg _

lemma sumList_panelCostFn_le (r : ℕ) :
    sumList (panelTerms r) (panelCostFn r) ≤ (C_const r : ℤ) := by
  unfold panelCostFn
  rw [sumList_const]
  have hlen : ((panelTerms r).length : ℤ) ≤ (((r + 1) ^ 3 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (panelTerms_length_le r)
  have hmul : ((panelTerms r).length : ℤ) * (panelCost r : ℤ) ≤
      (((r + 1) ^ 3 : ℕ) : ℤ) * (panelCost r : ℤ) :=
    Int.mul_le_mul_of_nonneg_right hlen (Int.natCast_nonneg _)
  have hC : (((r + 1) ^ 3 : ℕ) : ℤ) * (panelCost r : ℤ) = (C_const r : ℤ) := by
    exact_mod_cast mul_panelCost_eq_C_const r
  omega

end PanelIndex

section GenuineExpansion

/-- Loophole-free witness record for `LasserreMask.Expansion` that explicitly ties `Q` to
    `scale * unmaskedValue` (preventing the trivial `e = 0, Q = scale * value` shortcut!). -/
structure GenuineExpansionWitness {ι : Type} (terms : List ι) (cost : ι → ℤ) (s : ι → ℕ)
    (d value unmaskedValue : ℤ) (expectedError : ι → ℝ) where
  scale : ℤ
  Q : ℤ
  A : ι → ℤ
  B : ι → ℤ
  e : ι → ℤ
  hscale : 0 < scale
  hQ_eq : Q = scale * unmaskedValue
  hQ_nonneg : 0 ≤ Q
  hdecomp : scale * value = Q + sumList terms e
  he_eq : ∀ i ∈ terms, (e i : ℝ) = (scale : ℝ) * expectedError i
  hterm : ∀ i ∈ terms,
    0 ≤ A i ∧ 0 ≤ B i ∧
    d ^ s i * A i ≤ Q ∧ d ^ (s i + 1) * B i ≤ Q ∧
    e i ^ 2 ≤ cost i ^ 2 * A i * B i * d ^ (2 * s i)

/-- Every `GenuineExpansionWitness` projects directly to verbatim `LasserreMask.Expansion`. -/
theorem GenuineExpansionWitness.toExpansion {ι : Type} {terms : List ι} {cost : ι → ℤ} {s : ι → ℕ}
    {d value unmaskedValue : ℤ} {expectedError : ι → ℝ}
    (w : GenuineExpansionWitness terms cost s d value unmaskedValue expectedError) :
    LasserreMask.Expansion terms cost s d value :=
  ⟨w.scale, w.Q, w.A, w.B, w.e, w.hscale, w.hQ_nonneg, w.hdecomp, w.hterm⟩

/-- Expected real crossing error for panel `i = (s, m, l)` at integer scale `commonDenom q r`. -/
noncomputable def expectedPanelError (q r N : ℕ) [Fact q.Prime] (v : List ℕ → ℤ)
    (i : ℕ × ℕ × ℕ) : ℝ :=
  -((commonDenom q r : ℝ) *
    panelTerm ((Finset.range N).image (embZMod q)) (fun S => (liftVecActive q N v S : ℝ))
      r i.1 i.2.1 i.2.2)

/-- Construct the explicit loophole-free Fourier-mixture `GenuineExpansionWitness` for any
    `r ≥ 1`, `N : ℕ`, prime `q ≥ 2 * N + 3`, and integer vector `v : List ℕ → ℤ`. -/
noncomputable def buildGenuineExpansion {q r N : ℕ} [Fact q.Prime] (hr : 1 ≤ r)
    (hq : 2 * N + 3 ≤ q) (v : List ℕ → ℤ) :
    GenuineExpansionWitness (panelTerms r) (panelCostFn r) panelOverlap
      (4 * (C_const r : ℤ) ^ 2)
      (quadLasserre r N (muMasked q r N) v)
      (quadLasserre r N (muUnmasked q r N) (active 3 v))
      (expectedPanelError q r N v) := by
  classical
  have hq2 : q ≠ 2 := by omega
  let V : Finset (Fin 1 → ZMod q) := (Finset.range N).image (embZMod q)
  let idxV := V.powerset.filter (fun I => I.card ≤ r)
  let aQ : Finset (Fin 1 → ZMod q) → ℚ := liftVecActive q N v
  have ha_act : ∀ I, has3AP I → aQ I = 0 := liftVecActive_zero_of_has3AP q N v
  let Q_rat : ℚ := ∑ I ∈ idxV, ∑ J ∈ idxV, aQ I * aQ J * rawMoment (q := q) (n := 1) r (I ∪ J)
  let D : ℕ := commonDenom q r
  have hD_pos : 0 < D := commonDenom_pos q r
  let d_nat : ℕ := 4 * (C_const r) ^ 2
  -- Extract exact rational (A_rat, B_rat, e_rat) for every panel i ∈ panelTerms r
  have hpanel_ex : ∀ i : ℕ × ℕ × ℕ,
      ∃ triple : ℚ × ℚ × ℚ,
        i ∈ panelTerms r →
          (triple.2.2 : ℝ) = -panelTerm V (fun S => (aQ S : ℝ)) r i.1 i.2.1 i.2.2 ∧
          0 ≤ triple.1 ∧ 0 ≤ triple.2.1 ∧
          (d_nat : ℚ) ^ i.1 * triple.1 ≤ Q_rat ∧
          (d_nat : ℚ) ^ (i.1 + 1) * triple.2.1 ≤ Q_rat ∧
          triple.2.2 ^ 2 ≤ (panelCost r : ℚ) ^ 2 * triple.1 * triple.2.1 * (d_nat : ℚ) ^ (2 * i.1) := by
    intro i
    by_cases hi : i ∈ panelTerms r
    · have hmem := mem_panelTerms_iff.mp hi
      rcases panel_genuine_energies (q := q) (n := 1) (V := V) hq2 hr hmem.2.1 hmem.2.2 aQ ha_act with
        ⟨A_r, B_r, e_r, he_eq, hA_nn, hB_nn, hA_le, hB_le, he_sq⟩
      exact ⟨(A_r, B_r, e_r), fun _ => ⟨he_eq, hA_nn, hB_nn, hA_le, hB_le, he_sq⟩⟩
    · exact ⟨(0, 0, 0), fun h => absurd h hi⟩
  let A_rat (i : ℕ × ℕ × ℕ) : ℚ := (Classical.choose (hpanel_ex i)).1
  let B_rat (i : ℕ × ℕ × ℕ) : ℚ := (Classical.choose (hpanel_ex i)).2.1
  let e_rat (i : ℕ × ℕ × ℕ) : ℚ := (Classical.choose (hpanel_ex i)).2.2
  have hspec : ∀ i ∈ panelTerms r,
      (e_rat i : ℝ) = -panelTerm V (fun S => (aQ S : ℝ)) r i.1 i.2.1 i.2.2 ∧
      0 ≤ A_rat i ∧ 0 ≤ B_rat i ∧
      (d_nat : ℚ) ^ i.1 * A_rat i ≤ Q_rat ∧
      (d_nat : ℚ) ^ (i.1 + 1) * B_rat i ≤ Q_rat ∧
      e_rat i ^ 2 ≤ (panelCost r : ℚ) ^ 2 * A_rat i * B_rat i * (d_nat : ℚ) ^ (2 * i.1) :=
    fun i hi => Classical.choose_spec (hpanel_ex i) hi
  -- Clear all rational denominators across all panels with a single positive integer scaleNat!
  let termDen (i : ℕ × ℕ × ℕ) : ℕ :=
    Nat.lcm (((D : ℚ) * A_rat i).den) (Nat.lcm (((D : ℚ) * B_rat i).den) (((D : ℚ) * e_rat i).den))
  let scaleNat : ℕ := (panelTerms r).toFinset.lcm termDen
  have htermDen_ne : ∀ i, termDen i ≠ 0 := fun i => by
    unfold termDen
    exact Nat.lcm_ne_zero ((D : ℚ) * A_rat i).den_nz
      (Nat.lcm_ne_zero ((D : ℚ) * B_rat i).den_nz ((D : ℚ) * e_rat i).den_nz)
  have hscaleNat_pos : 0 < scaleNat := by
    apply Nat.pos_of_ne_zero
    unfold scaleNat
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi0⟩
    exact htermDen_ne i hi0
  have hdvdA : ∀ i ∈ panelTerms r, ((D : ℚ) * A_rat i).den ∣ scaleNat := fun i hi =>
    dvd_trans (Nat.dvd_lcm_left _ _) (Finset.dvd_lcm (List.mem_toFinset.mpr hi))
  have hdvdB : ∀ i ∈ panelTerms r, ((D : ℚ) * B_rat i).den ∣ scaleNat := fun i hi =>
    dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
      (Finset.dvd_lcm (List.mem_toFinset.mpr hi))
  have hdvde : ∀ i ∈ panelTerms r, ((D : ℚ) * e_rat i).den ∣ scaleNat := fun i hi =>
    dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
      (Finset.dvd_lcm (List.mem_toFinset.mpr hi))
  -- Define exact integer entries scale, Q, A, B, e
  let scale : ℤ := (scaleNat : ℤ)
  let Q : ℤ := scale * quadLasserre r N (muUnmasked q r N) (active 3 v)
  let A_int (i : ℕ × ℕ × ℕ) : ℤ := ((scaleNat : ℚ) * ((D : ℚ) * A_rat i)).num
  let B_int (i : ℕ × ℕ × ℕ) : ℤ := ((scaleNat : ℚ) * ((D : ℚ) * B_rat i)).num
  let e_int (i : ℕ × ℕ × ℕ) : ℤ := ((scaleNat : ℚ) * ((D : ℚ) * e_rat i)).num
  have hA_cast : ∀ i ∈ panelTerms r, (A_int i : ℚ) = (scaleNat : ℚ) * ((D : ℚ) * A_rat i) :=
    fun i hi => rat_mul_denom_num_eq _ (hdvdA i hi)
  have hB_cast : ∀ i ∈ panelTerms r, (B_int i : ℚ) = (scaleNat : ℚ) * ((D : ℚ) * B_rat i) :=
    fun i hi => rat_mul_denom_num_eq _ (hdvdB i hi)
  have he_cast : ∀ i ∈ panelTerms r, (e_int i : ℚ) = (scaleNat : ℚ) * ((D : ℚ) * e_rat i) :=
    fun i hi => rat_mul_denom_num_eq _ (hdvde i hi)
  have hQ_cast : (Q : ℚ) = (scaleNat : ℚ) * ((D : ℚ) * Q_rat) := by
    unfold Q scale
    push_cast
    rw [quadLasserre_unmasked_eq hq v]
  have hQ_rat_nn : 0 ≤ Q_rat := by
    have hR : (0 : ℝ) ≤ (Q_rat : ℝ) := by
      rw [unmasked_quad_eq_expectAll V r aQ]
      have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
      have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
      refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
      have hf_ne : ∀ w ∈ V, fProfile r tIdx ζ ω w ≠ 0 := fun w _ => by
        linarith [(fProfile_bounds hr tIdx ζ ω w).1]
      unfold uProfile
      rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne (fun S => (aQ S : ℝ))]
      refine Finset.sum_nonneg (fun H _ => ?_)
      have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
        Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
      positivity
    exact_mod_cast hR
  have hQ_nn : 0 ≤ Q := by
    have hq : (0 : ℚ) ≤ (Q : ℚ) := by
      rw [hQ_cast]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hQ_rat_nn)
    exact_mod_cast hq
  -- Verify exact decomposition: scale * quadLasserre r N (muMasked q r N) v = Q + sumList (panelTerms r) e_int
  have hdecomp : scale * quadLasserre r N (muMasked q r N) v = Q + sumList (panelTerms r) e_int := by
    have hR : ((scale * quadLasserre r N (muMasked q r N) v : ℤ) : ℝ) =
        ((Q + sumList (panelTerms r) e_int : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_add, sumList_panelTerms_cast]
      have hsum_e :
          ∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s),
            (e_int (s, m, l) : ℝ) =
          -((scaleNat : ℝ) * (D : ℝ) *
            ∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s),
              panelTerm V (fun S => (aQ S : ℝ)) r s m l) := by
        rw [← neg_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hmem : (s, m, l) ∈ panelTerms r := by
          rw [mem_panelTerms_iff]
          have hs' := Finset.mem_range.mp hs
          have hm' := Finset.mem_range.mp hm
          have hl' := Finset.mem_range.mp hl
          dsimp only
          omega
        have heq_q := he_cast (s, m, l) hmem
        have heq_r : (e_int (s, m, l) : ℝ) = (scaleNat : ℝ) * ((D : ℝ) * (e_rat (s, m, l) : ℝ)) := by
          exact_mod_cast heq_q
        rw [heq_r, (hspec (s, m, l) hmem).1]
        ring
      rw [hsum_e]
      have hdiff := quad_diff_eq_sum_panelTerms (q := q) (n := 1) V hr (fun S => (aQ S : ℝ))
      dsimp only at hdiff
      rw [← hdiff]
      have hQm : (quadLasserre r N (muMasked q r N) v : ℝ) =
          (D : ℝ) * ∑ I ∈ idxV, ∑ J ∈ idxV, (aQ I : ℝ) * (aQ J : ℝ) * (maskedMoment (q := q) (n := 1) r (I ∪ J) : ℝ) := by
        have hq' := quadLasserre_masked_eq (r := r) hq v
        dsimp only at hq'
        exact_mod_cast hq'
      have hQu : (Q : ℝ) =
          (scaleNat : ℝ) * ((D : ℝ) *
            ∑ I ∈ idxV, ∑ J ∈ idxV, (aQ I : ℝ) * (aQ J : ℝ) * (rawMoment (q := q) (n := 1) r (I ∪ J) : ℝ)) := by
        have hq' := hQ_cast
        unfold Q_rat at hq'
        exact_mod_cast hq'
      rw [hQm, hQu]
      have hscale_r : (scale : ℝ) = (scaleNat : ℝ) := by unfold scale; push_cast; rfl
      rw [hscale_r]
      ring
    exact_mod_cast hR
  -- Verify all five inequalities for every panel i ∈ panelTerms r
  have hterm : ∀ i ∈ panelTerms r,
      0 ≤ A_int i ∧ 0 ≤ B_int i ∧
      (4 * (C_const r : ℤ) ^ 2) ^ panelOverlap i * A_int i ≤ Q ∧
      (4 * (C_const r : ℤ) ^ 2) ^ (panelOverlap i + 1) * B_int i ≤ Q ∧
      e_int i ^ 2 ≤ panelCostFn r i ^ 2 * A_int i * B_int i * (4 * (C_const r : ℤ) ^ 2) ^ (2 * panelOverlap i) := by
    intro i hi
    rcases hspec i hi with ⟨_, hA_nn, hB_nn, hdA, hdB, he_sq⟩
    have hSD_nn : (0 : ℚ) ≤ (scaleNat : ℚ) * (D : ℚ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hA_i_nn : 0 ≤ A_int i := by
      have hq : (0 : ℚ) ≤ (A_int i : ℚ) := by
        rw [hA_cast i hi, ← mul_assoc]; exact mul_nonneg hSD_nn hA_nn
      exact_mod_cast hq
    have hB_i_nn : 0 ≤ B_int i := by
      have hq : (0 : ℚ) ≤ (B_int i : ℚ) := by
        rw [hB_cast i hi, ← mul_assoc]; exact mul_nonneg hSD_nn hB_nn
      exact_mod_cast hq
    have hdA_i : (4 * (C_const r : ℤ) ^ 2) ^ panelOverlap i * A_int i ≤ Q := by
      have hq : (((4 * (C_const r : ℤ) ^ 2) ^ panelOverlap i * A_int i : ℤ) : ℚ) ≤ (Q : ℚ) := by
        push_cast
        rw [hA_cast i hi, hQ_cast]
        have hd_eq : (4 * (C_const r : ℚ) ^ 2) = (d_nat : ℚ) := by unfold d_nat; push_cast; rfl
        rw [hd_eq]
        calc (d_nat : ℚ) ^ panelOverlap i * ((scaleNat : ℚ) * ((D : ℚ) * A_rat i))
            = ((scaleNat : ℚ) * (D : ℚ)) * ((d_nat : ℚ) ^ i.1 * A_rat i) := by unfold panelOverlap; ring
          _ ≤ ((scaleNat : ℚ) * (D : ℚ)) * Q_rat := mul_le_mul_of_nonneg_left hdA hSD_nn
          _ = (scaleNat : ℚ) * ((D : ℚ) * Q_rat) := by ring
      exact_mod_cast hq
    have hdB_i : (4 * (C_const r : ℤ) ^ 2) ^ (panelOverlap i + 1) * B_int i ≤ Q := by
      have hq : (((4 * (C_const r : ℤ) ^ 2) ^ (panelOverlap i + 1) * B_int i : ℤ) : ℚ) ≤ (Q : ℚ) := by
        push_cast
        rw [hB_cast i hi, hQ_cast]
        have hd_eq : (4 * (C_const r : ℚ) ^ 2) = (d_nat : ℚ) := by unfold d_nat; push_cast; rfl
        rw [hd_eq]
        calc (d_nat : ℚ) ^ (panelOverlap i + 1) * ((scaleNat : ℚ) * ((D : ℚ) * B_rat i))
            = ((scaleNat : ℚ) * (D : ℚ)) * ((d_nat : ℚ) ^ (i.1 + 1) * B_rat i) := by unfold panelOverlap; ring
          _ ≤ ((scaleNat : ℚ) * (D : ℚ)) * Q_rat := mul_le_mul_of_nonneg_left hdB hSD_nn
          _ = (scaleNat : ℚ) * ((D : ℚ) * Q_rat) := by ring
      exact_mod_cast hq
    have he_sq_i : e_int i ^ 2 ≤
        panelCostFn r i ^ 2 * A_int i * B_int i * (4 * (C_const r : ℤ) ^ 2) ^ (2 * panelOverlap i) := by
      have hq : ((e_int i ^ 2 : ℤ) : ℚ) ≤
          ((panelCostFn r i ^ 2 * A_int i * B_int i * (4 * (C_const r : ℤ) ^ 2) ^ (2 * panelOverlap i) : ℤ) : ℚ) := by
        push_cast
        rw [he_cast i hi, hA_cast i hi, hB_cast i hi]
        have hd_eq : (4 * (C_const r : ℚ) ^ 2) = (d_nat : ℚ) := by unfold d_nat; push_cast; rfl
        rw [hd_eq]
        unfold panelCostFn panelOverlap
        push_cast
        calc ((scaleNat : ℚ) * ((D : ℚ) * e_rat i)) ^ 2
            = ((scaleNat : ℚ) * (D : ℚ)) ^ 2 * e_rat i ^ 2 := by ring
          _ ≤ ((scaleNat : ℚ) * (D : ℚ)) ^ 2 *
                ((panelCost r : ℚ) ^ 2 * A_rat i * B_rat i * (d_nat : ℚ) ^ (2 * i.1)) :=
              mul_le_mul_of_nonneg_left he_sq (sq_nonneg _)
          _ = (panelCost r : ℚ) ^ 2 * ((scaleNat : ℚ) * ((D : ℚ) * A_rat i)) *
                ((scaleNat : ℚ) * ((D : ℚ) * B_rat i)) * (d_nat : ℚ) ^ (2 * i.1) := by ring
      exact_mod_cast hq
    exact ⟨hA_i_nn, hB_i_nn, hdA_i, hdB_i, he_sq_i⟩
  have he_panel_eq : ∀ i ∈ panelTerms r, (e_int i : ℝ) = (scale : ℝ) * expectedPanelError q r N v i := by
    intro i hi
    have hq' := he_cast i hi
    have hr' : (e_int i : ℝ) = (scaleNat : ℝ) * ((D : ℝ) * (e_rat i : ℝ)) := by exact_mod_cast hq'
    rw [hr', (hspec i hi).1]
    unfold expectedPanelError scale D V aQ
    push_cast
    ring
  exact ⟨scale, Q, A_int, B_int, e_int, Int.natCast_pos.mpr hscaleNat_pos, rfl, hQ_nn, hdecomp, he_panel_eq, hterm⟩

/-- When `v` is already 3-AP-active, `active 3 v = v`, so `w.Q = w.scale * quadLasserre r N μ_unmasked v`. -/
lemma active_three_eq_self {v : List ℕ → ℤ} (hv : ∀ I, hasKAP 3 I = true → v I = 0) :
    active 3 v = v := by
  funext I
  unfold active
  cases h : hasKAP 3 I
  · rfl
  · exact (hv I h).symm

/-- **Headline Theorem 1 (`lasserreMask_expansion_all_orders`)**:
    Uniformly for ALL `r ≥ 1`, `k ≥ 3`, `N ≥ 1`, constructs integer moment functions
    `μ_masked` and `μ_unmasked` at scale `D > 0` with `C = C_const r`, `d = 4 * C^2`,
    genuine Fourier-mixture panel decomposition `(panelTerms r, panelCostFn r, panelOverlap)`
    satisfying `sumList (panelTerms r) (panelCostFn r) ≤ C`, proves the loophole-free
    `GenuineExpansionWitness` AND verbatim `LasserreMask.Expansion`, and passes directly into
    verbatim `LasserreMask.feasible_of_expansion` to discharge `FeasibleLasserrePos r k N D μ_masked`
    with exact linear objective `16 * C^2 * sumObjLasserre N μ_masked = N * (3 * D)`! -/
theorem lasserreMask_expansion_all_orders {r k N : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k) (_hN : 1 ≤ N) :
    ∃ (D : ℕ) (μ_masked μ_unmasked : List ℕ → ℤ) (errFn : (List ℕ → ℤ) → (ℕ × ℕ × ℕ) → ℝ),
      let C : ℤ := (C_const r : ℤ)
      let d : ℤ := 4 * C ^ 2
      0 < D ∧
      0 < C ∧
      (∀ i ∈ panelTerms r, 0 ≤ panelCostFn r i) ∧
      sumList (panelTerms r) (panelCostFn r) ≤ C ∧
      (∀ v : List ℕ → ℤ, (∀ I, hasKAP k I = true → v I = 0) →
        Nonempty (GenuineExpansionWitness (panelTerms r) (panelCostFn r) panelOverlap d
          (quadLasserre r N μ_masked v) (quadLasserre r N μ_unmasked (active 3 v)) (errFn v))) ∧
      (∀ v : List ℕ → ℤ, (∀ I, hasKAP k I = true → v I = 0) →
        LasserreMask.Expansion (panelTerms r) (panelCostFn r) panelOverlap d
          (quadLasserre r N μ_masked v)) ∧
      FeasibleLasserrePos r k N D μ_masked ∧
      16 * C ^ 2 * sumObjLasserre N μ_masked = (N : ℤ) * (3 * (D : ℤ)) := by
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have : Fact q.Prime := ⟨hqprime⟩
  let D := commonDenom q r
  let μ_masked := muMasked q r N
  let μ_unmasked := muUnmasked q r N
  let C : ℤ := (C_const r : ℤ)
  let d : ℤ := 4 * C ^ 2
  have hC_pos : 0 < C := Int.natCast_pos.mpr (C_const_pos hr)
  have hd_ge : C ^ 2 ≤ d := by
    have hsq : 0 ≤ C ^ 2 := sq_nonneg C
    unfold d; omega
  have hcost_nn : ∀ i ∈ panelTerms r, 0 ≤ panelCostFn r i := panelCostFn_nonneg r
  have hbudget : sumList (panelTerms r) (panelCostFn r) ≤ C := sumList_panelCostFn_le r
  have hD_pos : 0 < D := commonDenom_pos q r
  have hnorm : μ_masked [] = (D : ℤ) := muMasked_empty hqge
  have hzero : ∀ U, hasKAP k U = true → μ_masked U = 0 := muMasked_zero_of_hasKAP hk
  have hpos : ∀ U, 0 ≤ μ_masked U := muMasked_nonneg hr
  have hsingle : ∀ i < N, 16 * C ^ 2 * μ_masked [i] = 3 * (D : ℤ) :=
    fun i hi => muMasked_singleton_eq hr hqge hi
  have hgen : ∀ v : List ℕ → ℤ, (∀ I, hasKAP k I = true → v I = 0) →
      Nonempty (GenuineExpansionWitness (panelTerms r) (panelCostFn r) panelOverlap d
        (quadLasserre r N μ_masked v) (quadLasserre r N μ_unmasked (active 3 v))
        (expectedPanelError q r N v)) :=
    fun v _ => ⟨buildGenuineExpansion hr hqge v⟩
  have hexp : ∀ v : List ℕ → ℤ, (∀ I, hasKAP k I = true → v I = 0) →
      LasserreMask.Expansion (panelTerms r) (panelCostFn r) panelOverlap d
        (quadLasserre r N μ_masked v) :=
    fun v _ => (buildGenuineExpansion hr hqge v).toExpansion
  have hfeas := LasserreMask.feasible_of_expansion hC_pos hd_ge hcost_nn hbudget
    hD_pos hnorm hzero hpos hsingle hexp
  exact ⟨D, μ_masked, μ_unmasked, expectedPanelError q r N,
    hD_pos, hC_pos, hcost_nn, hbudget, hgen, hexp, hfeas.1, hfeas.2⟩

/-- **Headline Theorem 2 (`lasserreMask_order_three_instantiated`)**:
    Direct instantiation of verbatim `LasserreMask.order_three` at `r = 3, k = 3` for ALL `N ≥ 1`,
    with `Q = scale * quadLasserre 3 N μ_unmasked v` (no projection needed since `k = 3`)! -/
theorem lasserreMask_order_three_instantiated {N : ℕ} (_hN : 1 ≤ N) :
    ∃ (D : ℕ) (μ_masked μ_unmasked : List ℕ → ℤ) (errFn : (List ℕ → ℤ) → (ℕ × ℕ × ℕ) → ℝ),
      let C : ℤ := (C_const 3 : ℤ)
      0 < D ∧
      (∀ v : List ℕ → ℤ, (∀ I, hasKAP 3 I = true → v I = 0) →
        Nonempty (GenuineExpansionWitness (panelTerms 3) (panelCostFn 3) panelOverlap (4 * C ^ 2)
          (quadLasserre 3 N μ_masked v) (quadLasserre 3 N μ_unmasked v) (errFn v))) ∧
      FeasibleLasserrePos 3 3 N D μ_masked ∧
      16 * C ^ 2 * sumObjLasserre N μ_masked = (N : ℤ) * (3 * (D : ℤ)) := by
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have : Fact q.Prime := ⟨hqprime⟩
  let D := commonDenom q 3
  let μ_masked := muMasked q 3 N
  let μ_unmasked := muUnmasked q 3 N
  let C : ℤ := (C_const 3 : ℤ)
  have hC_pos : 0 < C := Int.natCast_pos.mpr (C_const_pos (by omega))
  have hcost_nn : ∀ i ∈ panelTerms 3, 0 ≤ panelCostFn 3 i := panelCostFn_nonneg 3
  have hbudget : sumList (panelTerms 3) (panelCostFn 3) ≤ C := sumList_panelCostFn_le 3
  have hD_pos : 0 < D := commonDenom_pos q 3
  have hnorm : μ_masked [] = (D : ℤ) := muMasked_empty hqge
  have hzero : ∀ U, hasKAP 3 U = true → μ_masked U = 0 := muMasked_zero_of_hasKAP (le_refl 3)
  have hpos : ∀ U, 0 ≤ μ_masked U := muMasked_nonneg (by omega)
  have hsingle : ∀ i < N, 16 * C ^ 2 * μ_masked [i] = 3 * (D : ℤ) :=
    fun i hi => muMasked_singleton_eq (by omega) hqge hi
  have hgen : ∀ v : List ℕ → ℤ, (∀ I, hasKAP 3 I = true → v I = 0) →
      Nonempty (GenuineExpansionWitness (panelTerms 3) (panelCostFn 3) panelOverlap (4 * C ^ 2)
        (quadLasserre 3 N μ_masked v) (quadLasserre 3 N μ_unmasked v) (expectedPanelError q 3 N v)) := by
    intro v hv
    have hact : active 3 v = v := active_three_eq_self hv
    have w := buildGenuineExpansion (q := q) (r := 3) (N := N) (by omega) hqge v
    rw [hact] at w
    exact ⟨w⟩
  have hexp : ∀ v : List ℕ → ℤ, (∀ I, hasKAP 3 I = true → v I = 0) →
      LasserreMask.Expansion (panelTerms 3) (panelCostFn 3) panelOverlap (4 * C ^ 2)
        (quadLasserre 3 N μ_masked v) :=
    fun v _ => (buildGenuineExpansion (q := q) (r := 3) (N := N) (by omega) hqge v).toExpansion
  -- Direct application of verbatim `LasserreMask.order_three`!
  have hord3 := LasserreMask.order_three hC_pos hcost_nn hbudget hD_pos hnorm hzero hpos hsingle hexp
  exact ⟨D, μ_masked, μ_unmasked, expectedPanelError q 3 N, hD_pos, hgen, hord3.1, hord3.2⟩

end GenuineExpansion

section NonTrivialityWitness

/-- Concrete 3-AP-active test vector on `[0, 3)`: `v([0]) = 1`, `v([1, 2]) = 1`, else `0`.
    Their union `[0] ∪ [1, 2] = [0, 1, 2]` creates a crossing 3-AP! -/
def witVec (I : List ℕ) : ℤ :=
  if I = [0] ∨ I = [1, 2] then 1 else 0

lemma witVec_active : ∀ I, hasKAP 3 I = true → witVec I = 0 := by
  intro I hI
  unfold witVec
  split_ifs with h
  · rcases h with rfl | rfl <;> exact absurd hI (by decide)
  · rfl

lemma witVec_nonneg (I : List ℕ) : 0 ≤ witVec I := by
  unfold witVec; split_ifs <;> omega

lemma expectAll_pos_of_lower {q n : ℕ} [Fact q.Prime] (r : ℕ)
    (F : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ)
    {c : ℝ} (hc : 0 < c) (hF : ∀ t ζ ω, c ≤ F t ζ ω) :
    0 < expectAll r F := by
  have hge : expectAll (q := q) (n := n) r (fun _ _ _ => c) ≤ expectAll r F := by
    have hsub : 0 ≤ expectAll r (fun t ζ ω => F t ζ ω - c) :=
      expectAll_nonneg r _ (fun t ζ ω => by linarith [hF t ζ ω])
    rw [expectAll_sub] at hsub
    linarith
  rw [expectAll_const] at hge
  linarith

lemma rawMoment_pos {q n : ℕ} [Fact q.Prime] {r : ℕ} (hr : 1 ≤ r) (S : Finset (Fin n → ZMod q)) :
    0 < rawMoment (q := q) (n := n) r S := by
  have hR : (0 : ℝ) < (rawMoment (q := q) (n := n) r S : ℝ) := by
    rw [rawMoment_eq]
    have hp : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
    have hc : 0 < ((p_rat r : ℝ) * (1 / 4 : ℝ)) ^ S.card := by positivity
    refine expectAll_pos_of_lower r _ hc (fun t ζ ω => ?_)
    have hpt : ∀ v ∈ S, (p_rat r : ℝ) * (1 / 4 : ℝ) ≤ uProfile r t ζ ω v := fun v _ => by
      unfold uProfile
      have hf := (fProfile_bounds hr t ζ ω v).1
      nlinarith
    calc ((p_rat r : ℝ) * (1 / 4 : ℝ)) ^ S.card
        = ∏ _v ∈ S, ((p_rat r : ℝ) * (1 / 4 : ℝ)) := by simp
      _ ≤ ∏ v ∈ S, uProfile r t ζ ω v := by
          gcongr with v hv
          exact hpt v hv
  exact_mod_cast hR

/-- **Headline Theorem 3 (`expansion_nontrivial_errors` — Anti-Loophole Witness)**:
    Exhibits the concrete instance `r = 3, k = 3, N = 3, q = 11`, `v([0]) = 1, v([1, 2]) = 1`,
    proving that our constructed `GenuineExpansionWitness` `w` has:
    1. `w.Q = w.scale * quadLasserre 3 3 μ_unmasked witVec` (exact unmasked reference form),
    2. `w.scale * quadLasserre 3 3 μ_masked witVec = w.Q + sumList (panelTerms 3) w.e`,
    3. `quadLasserre 3 3 μ_masked witVec < quadLasserre 3 3 μ_unmasked witVec`,
    4. `sumList (panelTerms 3) w.e < 0` (hence `sumList (panelTerms 3) w.e ≠ 0`),
    5. `w.e (0, 1, 2) < 0` AND `w.e (0, 2, 1) < 0` (literally negative crossing-panel errors!),
    6. `w.toExpansion` satisfies verbatim `LasserreMask.Expansion`! -/
theorem expansion_nontrivial_errors :
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    let μ_masked := muMasked 11 3 3
    let μ_unmasked := muUnmasked 11 3 3
    let w := buildGenuineExpansion (q := 11) (r := 3) (N := 3) (by omega) (by omega) witVec
    (∀ I, hasKAP 3 I = true → witVec I = 0) ∧
    w.Q = w.scale * quadLasserre 3 3 μ_unmasked witVec ∧
    w.scale * quadLasserre 3 3 μ_masked witVec = w.Q + sumList (panelTerms 3) w.e ∧
    quadLasserre 3 3 μ_masked witVec < quadLasserre 3 3 μ_unmasked witVec ∧
    sumList (panelTerms 3) w.e < 0 ∧
    sumList (panelTerms 3) w.e ≠ 0 ∧
    w.e (0, 1, 2) < 0 ∧
    w.e (0, 2, 1) < 0 ∧
    LasserreMask.Expansion (panelTerms 3) (panelCostFn 3) panelOverlap
      (4 * (C_const 3 : ℤ) ^ 2) (quadLasserre 3 3 μ_masked witVec) := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let μ_masked := muMasked 11 3 3
  let μ_unmasked := muUnmasked 11 3 3
  let w := buildGenuineExpansion (q := 11) (r := 3) (N := 3) (by omega) (by omega) witVec
  have hact : active 3 witVec = witVec := active_three_eq_self witVec_active
  have hQ_eq : w.Q = w.scale * quadLasserre 3 3 μ_unmasked witVec :=
    w.hQ_eq.trans (congrArg (fun f => w.scale * quadLasserre 3 3 μ_unmasked f) hact)
  -- Prove quadLasserre 3 3 μ_masked witVec < quadLasserre 3 3 μ_unmasked witVec
  have hstrict : quadLasserre 3 3 μ_masked witVec < quadLasserre 3 3 μ_unmasked witVec := by
    have hlt_R : (quadLasserre 3 3 μ_masked witVec : ℚ) < (quadLasserre 3 3 μ_unmasked witVec : ℚ) := by
      have hU := quadLasserre_unmasked_eq (q := 11) (r := 3) (N := 3) (by omega) witVec
      have hM := quadLasserre_masked_eq (q := 11) (r := 3) (N := 3) (by omega) witVec
      rw [hact] at hU
      dsimp only at hU hM
      rw [hU, hM]
      have hD : (0 : ℚ) < (commonDenom 11 3 : ℚ) := Nat.cast_pos.mpr (commonDenom_pos 11 3)
      apply mul_lt_mul_of_pos_left _ hD
      let V := (Finset.range 3).image (embZMod 11)
      let idxV := V.powerset.filter (fun I => I.card ≤ 3)
      let aQ := liftVecActive 11 3 witVec
      have haQ_nn : ∀ I, 0 ≤ aQ I := fun I => by
        unfold aQ liftVecActive
        split_ifs
        · exact_mod_cast witVec_nonneg _
        · exact le_rfl
      have hterm_le : ∀ I ∈ idxV, ∀ J ∈ idxV,
          aQ I * aQ J * maskedMoment (q := 11) (n := 1) 3 (I ∪ J) ≤
          aQ I * aQ J * rawMoment (q := 11) (n := 1) 3 (I ∪ J) := fun I _ J _ => by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (haQ_nn I) (haQ_nn J))
        unfold maskedMoment
        split_ifs
        · exact le_of_lt (rawMoment_pos (by omega) _)
        · exact le_rfl
      -- Strict inequality at I0 = listImg 11 [0], J0 = listImg 11 [1, 2]
      let I0 := listImg 11 [0]
      let J0 := listImg 11 [1, 2]
      have h0_mem : [0] ∈ subsetsLe 3 3 := by
        rw [mem_subsetsLe_iff]; refine ⟨by simp, by simp, fun x hx => by simp at hx; omega⟩
      have h12_mem : [1, 2] ∈ subsetsLe 3 3 := by
        rw [mem_subsetsLe_iff]; refine ⟨by simp, by decide, fun x hx => by simp at hx; omega⟩
      have hI0_idx : I0 ∈ idxV := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro w hw; simp [I0, listImg] at hw; subst hw
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · simp [I0, listImg]
      have hJ0_idx : J0 ∈ idxV := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro w hw; simp [J0, listImg] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by omega), rfl⟩
        · exact (Finset.card_image_le.trans (List.toFinset_card_le [1, 2])).trans (by decide)
      have haI0 : aQ I0 = 1 := by
        have h := liftVecActive_listImg (q := 11) (N := 3) (r := 3) (by omega) witVec h0_mem
        rw [hact] at h; simpa [aQ, I0, witVec] using h
      have haJ0 : aQ J0 = 1 := by
        have h := liftVecActive_listImg (q := 11) (N := 3) (r := 3) (by omega) witVec h12_mem
        rw [hact] at h; simpa [aQ, J0, witVec] using h
      have h3ap_IJ : has3AP (I0 ∪ J0) := by
        rw [← listImg_unionSorted]
        have hu : unionSorted [0] [1, 2] = [0, 1, 2] := by simp [unionSorted]
        rw [hu]
        exact (hasKAP_three_iff_has3AP (q := 11) (N := 3) (by omega) (fun x hx => by simp at hx; omega)).mp (by decide)
      have hstrict_pair :
          aQ I0 * aQ J0 * maskedMoment (q := 11) (n := 1) 3 (I0 ∪ J0) <
          aQ I0 * aQ J0 * rawMoment (q := 11) (n := 1) 3 (I0 ∪ J0) := by
        rw [haI0, haJ0, one_mul, one_mul, one_mul, maskedMoment_zero_of_has3AP 3 h3ap_IJ]
        exact rawMoment_pos (q := 11) (n := 1) (r := 3) (by omega) (I0 ∪ J0)
      exact Finset.sum_lt_sum (fun I hI => Finset.sum_le_sum (fun J hJ => hterm_le I hI J hJ))
        ⟨I0, hI0_idx, Finset.sum_lt_sum (fun J hJ => hterm_le I0 hI0_idx J hJ) ⟨J0, hJ0_idx, hstrict_pair⟩⟩
    exact_mod_cast hlt_R
  have hsum_neg : sumList (panelTerms 3) w.e < 0 := by
    have h1 := w.hdecomp
    rw [hQ_eq] at h1
    have hsc := w.hscale
    have hsub : 0 < w.scale * (quadLasserre 3 3 μ_unmasked witVec - quadLasserre 3 3 μ_masked witVec) :=
      Int.mul_pos hsc (Int.sub_pos.mpr hstrict)
    have hlin : sumList (panelTerms 3) w.e =
        -(w.scale * (quadLasserre 3 3 μ_unmasked witVec - quadLasserre 3 3 μ_masked witVec)) := by
      have hmul : w.scale * (quadLasserre 3 3 μ_unmasked witVec - quadLasserre 3 3 μ_masked witVec) =
          w.scale * quadLasserre 3 3 μ_unmasked witVec - w.scale * quadLasserre 3 3 μ_masked witVec :=
        Int.mul_sub _ _ _
      rw [hmul, h1]
      ring
    rw [hlin]
    exact neg_lt_zero.mpr hsub
  have hsum_ne : sumList (panelTerms 3) w.e ≠ 0 := ne_of_lt hsum_neg
  -- Now prove w.e (0, 1, 2) < 0 and w.e (0, 2, 1) < 0 by showing panelTerm V a 3 0 1 2 > 0 and panelTerm V a 3 0 2 1 > 0!
  let V : Finset (Fin 1 → ZMod 11) := (Finset.range 3).image (embZMod 11)
  let aQ := liftVecActive 11 3 witVec
  let a : Finset (Fin 1 → ZMod 11) → ℝ := fun S => (aQ S : ℝ)
  have hp_pos : (0 : ℝ) < p_rat 3 := by exact_mod_cast p_rat_pos (by omega)
  have hv0 : embZMod 11 0 ∈ V := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hv1 : embZMod 11 1 ∈ V := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
  have hv2 : embZMod 11 2 ∈ V := Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by omega), rfl⟩
  have hne01 : embZMod 11 0 ≠ embZMod 11 1 := fun h => by
    have := embZMod_injOn (q := 11) (N := 3) (by omega) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) h
    omega
  have hne02 : embZMod 11 0 ≠ embZMod 11 2 := fun h => by
    have := embZMod_injOn (q := 11) (N := 3) (by omega) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) h
    omega
  have hne12 : embZMod 11 1 ≠ embZMod 11 2 := fun h => by
    have := embZMod_injOn (q := 11) (N := 3) (by omega) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) h
    omega
  have ha_nn : ∀ S, 0 ≤ a S := fun S => by
    unfold a aQ liftVecActive
    split_ifs
    · exact_mod_cast witVec_nonneg _
    · simp
  have ha0 : a {embZMod 11 0} = 1 := by
    have h0_mem : [0] ∈ subsetsLe 3 3 := by
      rw [mem_subsetsLe_iff]; refine ⟨by simp, by simp, fun x hx => by simp at hx; omega⟩
    have h := liftVecActive_listImg (q := 11) (N := 3) (r := 3) (by omega) witVec h0_mem
    rw [hact] at h
    have : aQ {embZMod 11 0} = 1 := by simpa [aQ, listImg, witVec] using h
    simp [a, this]
  have ha12 : a {embZMod 11 1, embZMod 11 2} = 1 := by
    have h12_mem : [1, 2] ∈ subsetsLe 3 3 := by
      rw [mem_subsetsLe_iff]; refine ⟨by simp, by decide, fun x hx => by simp at hx; omega⟩
    have h := liftVecActive_listImg (q := 11) (N := 3) (r := 3) (by omega) witVec h12_mem
    rw [hact] at h
    have : aQ {embZMod 11 1, embZMod 11 2} = 1 := by
      have himg : listImg 11 [1, 2] = {embZMod 11 1, embZMod 11 2} := by
        ext u; simp [listImg]
      rw [← himg]; simpa [aQ, witVec] using h
    simp [a, this]
  have h3ap012 : has3AP ({embZMod 11 0} ∪ {embZMod 11 1, embZMod 11 2}) := by
    refine ⟨embZMod 11 0, by simp, embZMod 11 1, by simp, embZMod 11 2, by simp,
      hne01, hne02, hne12, ?_⟩
    funext _; simp [embZMod]
  -- Helper: bTuple a (p_rat 3) 3 is always nonnegative
  have hb_nn : ∀ {s m : ℕ} (h : Fin s → V) (x : Fin m → V), 0 ≤ bTuple a (p_rat 3 : ℝ) 3 h x := fun h x => by
    unfold bTuple
    split_ifs
    · exact mul_nonneg (pow_nonneg (le_of_lt hp_pos) _) (ha_nn _)
    · exact le_rfl
  let x1 : Fin 1 → V := fun _ => ⟨embZMod 11 0, hv0⟩
  let y2 : Fin 2 → V := fun k => if k.1 = 0 then ⟨embZMod 11 1, hv1⟩ else ⟨embZMod 11 2, hv2⟩
  have hts_x1 : tupleSet x1 = {embZMod 11 0} := by
    ext u; simp [tupleSet, x1]
  have hts_y2 : tupleSet y2 = {embZMod 11 1, embZMod 11 2} := by
    ext u; simp only [tupleSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.exists_fin_two, y2]
    simp [eq_comm]
  have hts_nil : tupleSet (Fin.elim0 : Fin 0 → V) = ∅ := by
    ext u; simp [tupleSet]
  have hinj_x1 : Function.Injective (Fin.append (Fin.elim0 : Fin 0 → V) x1) := by
    intro i j _; exact Fin.ext (by omega)
  have hinj_y2 : Function.Injective (Fin.append (Fin.elim0 : Fin 0 → V) y2) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hv : (Fin.append (Fin.elim0 : Fin 0 → V) y2 ⟨0, by omega⟩).1 =
          (Fin.append (Fin.elim0 : Fin 0 → V) y2 ⟨1, by omega⟩).1 := congrArg Subtype.val hij
      simp [y2, Fin.append, Fin.addCases] at hv
      exact hne12 hv
    · exfalso
      have hv : (Fin.append (Fin.elim0 : Fin 0 → V) y2 ⟨1, by omega⟩).1 =
          (Fin.append (Fin.elim0 : Fin 0 → V) y2 ⟨0, by omega⟩).1 := congrArg Subtype.val hij
      simp [y2, Fin.append, Fin.addCases] at hv
      exact hne12 hv.symm
    · rfl
  have hbx1 : bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) x1 = (p_rat 3 : ℝ) := by
    unfold bTuple
    split_ifs with hcond
    · simp [hts_nil, hts_x1, ha0]
    · exact absurd ⟨by omega, hinj_x1⟩ hcond
  have hby2 : bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) y2 = (p_rat 3 : ℝ) ^ 2 := by
    unfold bTuple
    split_ifs with hcond
    · simp [hts_nil, hts_y2, ha12]
    · exact absurd ⟨by omega, hinj_y2⟩ hcond
  have hpanel012_pos : 0 < panelTerm V a 3 0 1 2 := by
    unfold panelTerm
    apply mul_pos (by positivity)
    have hc : 0 < (p_rat 3 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 3 := by positivity
    refine expectAll_pos_of_lower 3 _ hc (fun tIdx ζ ω => ?_)
    have hnn_term : ∀ (h : Fin 0 → V) (x : Fin 1 → V) (y : Fin 2 → V),
        0 ≤ (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
          bTuple a (p_rat 3 : ℝ) 3 h x * bTuple a (p_rat 3 : ℝ) 3 h y *
            (∏ i : Fin 0, fProfile 3 tIdx ζ ω (h i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω (h i).1)) *
            (∏ j : Fin 1, fProfile 3 tIdx ζ ω (x j).1) *
            (∏ k : Fin 2, fProfile 3 tIdx ζ ω (y k).1)
        else 0) := fun h x y => by
      split_ifs
      · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb_nn h x) (hb_nn h y)) (by simp)) ?_) ?_
        · exact Finset.prod_nonneg (fun j _ => by linarith [(fProfile_bounds (by omega) tIdx ζ ω (x j).1).1])
        · exact Finset.prod_nonneg (fun k _ => by linarith [(fProfile_bounds (by omega) tIdx ζ ω (y k).1).1])
      · exact le_rfl
    have hsingle_le :
        (if has3AP ((tupleSet (Fin.elim0 : Fin 0 → V) ∪ tupleSet x1) ∪ (tupleSet (Fin.elim0 : Fin 0 → V) ∪ tupleSet y2)) then
          bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) x1 * bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) y2 *
            (∏ i : Fin 0, fProfile 3 tIdx ζ ω ((Fin.elim0 : Fin 0 → V) i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω ((Fin.elim0 : Fin 0 → V) i).1)) *
            (∏ j : Fin 1, fProfile 3 tIdx ζ ω (x1 j).1) *
            (∏ k : Fin 2, fProfile 3 tIdx ζ ω (y2 k).1)
        else 0) ≤
        ∑ h : Fin 0 → V, ∑ x : Fin 1 → V, ∑ y : Fin 2 → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat 3 : ℝ) 3 h x * bTuple a (p_rat 3 : ℝ) 3 h y *
              (∏ i : Fin 0, fProfile 3 tIdx ζ ω (h i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω (h i).1)) *
              (∏ j : Fin 1, fProfile 3 tIdx ζ ω (x j).1) *
              (∏ k : Fin 2, fProfile 3 tIdx ζ ω (y k).1)
          else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun h _ => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hnn_term h x y))) (Finset.mem_univ (Fin.elim0 : Fin 0 → V)))
      refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => hnn_term Fin.elim0 x y)) (Finset.mem_univ x1))
      exact Finset.single_le_sum (fun y _ => hnn_term Fin.elim0 x1 y) (Finset.mem_univ y2)
    refine le_trans ?_ hsingle_le
    simp only [hts_nil, Finset.empty_union, hts_x1, hts_y2, h3ap012, ↓reduceIte, hbx1, hby2,
               Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_two,
               x1, y2, Fin.val_zero, Fin.val_one, one_ne_zero]
    have hf0 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 0)).1
    have hf1 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 1)).1
    have hf2 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 2)).1
    have hprod_ge : (1 / 4 : ℝ) ^ 3 ≤ fProfile 3 tIdx ζ ω (embZMod 11 0) *
        (fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2)) := by
      have h12 : (1 / 4 : ℝ) * (1 / 4 : ℝ) ≤ fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2) := by nlinarith
      nlinarith
    have hp3 : (p_rat 3 : ℝ) * (p_rat 3 : ℝ) ^ 2 = (p_rat 3 : ℝ) ^ 3 := by ring
    calc (p_rat 3 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 3
        ≤ (p_rat 3 : ℝ) ^ 3 * (fProfile 3 tIdx ζ ω (embZMod 11 0) *
            (fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2))) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = _ := by rw [← hp3]; ring
  have hpanel021_pos : 0 < panelTerm V a 3 0 2 1 := by
    unfold panelTerm
    apply mul_pos (by positivity)
    have hc : 0 < (p_rat 3 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 3 := by positivity
    refine expectAll_pos_of_lower 3 _ hc (fun tIdx ζ ω => ?_)
    have hnn_term : ∀ (h : Fin 0 → V) (x : Fin 2 → V) (y : Fin 1 → V),
        0 ≤ (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
          bTuple a (p_rat 3 : ℝ) 3 h x * bTuple a (p_rat 3 : ℝ) 3 h y *
            (∏ i : Fin 0, fProfile 3 tIdx ζ ω (h i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω (h i).1)) *
            (∏ j : Fin 2, fProfile 3 tIdx ζ ω (x j).1) *
            (∏ k : Fin 1, fProfile 3 tIdx ζ ω (y k).1)
        else 0) := fun h x y => by
      split_ifs
      · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb_nn h x) (hb_nn h y)) (by simp)) ?_) ?_
        · exact Finset.prod_nonneg (fun j _ => by linarith [(fProfile_bounds (by omega) tIdx ζ ω (x j).1).1])
        · exact Finset.prod_nonneg (fun k _ => by linarith [(fProfile_bounds (by omega) tIdx ζ ω (y k).1).1])
      · exact le_rfl
    have hsingle_le :
        (if has3AP ((tupleSet (Fin.elim0 : Fin 0 → V) ∪ tupleSet y2) ∪ (tupleSet (Fin.elim0 : Fin 0 → V) ∪ tupleSet x1)) then
          bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) y2 * bTuple a (p_rat 3 : ℝ) 3 (Fin.elim0 : Fin 0 → V) x1 *
            (∏ i : Fin 0, fProfile 3 tIdx ζ ω ((Fin.elim0 : Fin 0 → V) i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω ((Fin.elim0 : Fin 0 → V) i).1)) *
            (∏ j : Fin 2, fProfile 3 tIdx ζ ω (y2 j).1) *
            (∏ k : Fin 1, fProfile 3 tIdx ζ ω (x1 k).1)
        else 0) ≤
        ∑ h : Fin 0 → V, ∑ x : Fin 2 → V, ∑ y : Fin 1 → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat 3 : ℝ) 3 h x * bTuple a (p_rat 3 : ℝ) 3 h y *
              (∏ i : Fin 0, fProfile 3 tIdx ζ ω (h i).1 * (1 - (p_rat 3 : ℝ) * fProfile 3 tIdx ζ ω (h i).1)) *
              (∏ j : Fin 2, fProfile 3 tIdx ζ ω (x j).1) *
              (∏ k : Fin 1, fProfile 3 tIdx ζ ω (y k).1)
          else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun h _ => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hnn_term h x y))) (Finset.mem_univ (Fin.elim0 : Fin 0 → V)))
      refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => hnn_term Fin.elim0 x y)) (Finset.mem_univ y2))
      exact Finset.single_le_sum (fun y _ => hnn_term Fin.elim0 y2 y) (Finset.mem_univ x1)
    refine le_trans ?_ hsingle_le
    have h3ap021 : has3AP ({embZMod 11 1, embZMod 11 2} ∪ {embZMod 11 0}) := by
      rw [Finset.union_comm]; exact h3ap012
    simp only [hts_nil, Finset.empty_union, hts_x1, hts_y2, h3ap021, ↓reduceIte, hbx1, hby2,
               Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_two,
               x1, y2, Fin.val_zero, Fin.val_one, one_ne_zero]
    have hf0 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 0)).1
    have hf1 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 1)).1
    have hf2 := (fProfile_bounds (by omega) tIdx ζ ω (embZMod 11 2)).1
    have hprod_ge : (1 / 4 : ℝ) ^ 3 ≤ fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2) *
        fProfile 3 tIdx ζ ω (embZMod 11 0) := by
      have h12 : (1 / 4 : ℝ) * (1 / 4 : ℝ) ≤ fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2) := by nlinarith
      nlinarith
    have hp3 : (p_rat 3 : ℝ) ^ 2 * (p_rat 3 : ℝ) = (p_rat 3 : ℝ) ^ 3 := by ring
    calc (p_rat 3 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 3
        ≤ (p_rat 3 : ℝ) ^ 3 * (fProfile 3 tIdx ζ ω (embZMod 11 1) * fProfile 3 tIdx ζ ω (embZMod 11 2) *
            fProfile 3 tIdx ζ ω (embZMod 11 0)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = _ := by rw [← hp3]; ring
  have he012_neg : w.e (0, 1, 2) < 0 := by
    have hmem012 : (0, 1, 2) ∈ panelTerms 3 := mem_panelTerms_iff.mpr (by dsimp only; omega)
    have hR : (w.e (0, 1, 2) : ℝ) < 0 := by
      have he_eq := w.he_eq (0, 1, 2) hmem012
      unfold expectedPanelError at he_eq
      rw [he_eq]
      have hsc : (0 : ℝ) < (w.scale : ℝ) := Int.cast_pos.mpr w.hscale
      have hD : (0 : ℝ) < (commonDenom 11 3 : ℝ) := Nat.cast_pos.mpr (commonDenom_pos 11 3)
      have hpos_prod : 0 < (commonDenom 11 3 : ℝ) * panelTerm V a 3 0 1 2 :=
        mul_pos hD hpanel012_pos
      nlinarith
    exact_mod_cast hR
  have he021_neg : w.e (0, 2, 1) < 0 := by
    have hmem021 : (0, 2, 1) ∈ panelTerms 3 := mem_panelTerms_iff.mpr (by dsimp only; omega)
    have hR : (w.e (0, 2, 1) : ℝ) < 0 := by
      have he_eq := w.he_eq (0, 2, 1) hmem021
      unfold expectedPanelError at he_eq
      rw [he_eq]
      have hsc : (0 : ℝ) < (w.scale : ℝ) := Int.cast_pos.mpr w.hscale
      have hD : (0 : ℝ) < (commonDenom 11 3 : ℝ) := Nat.cast_pos.mpr (commonDenom_pos 11 3)
      have hpos_prod : 0 < (commonDenom 11 3 : ℝ) * panelTerm V a 3 0 2 1 :=
        mul_pos hD hpanel021_pos
      nlinarith
    exact_mod_cast hR
  exact ⟨witVec_active, hQ_eq, w.hdecomp, hstrict, hsum_neg, hsum_ne, he012_neg, he021_neg, w.toExpansion⟩

end NonTrivialityWitness

end LasserreMaskInstantiation
