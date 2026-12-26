module

public import MORQ71Mathlib.Basic

/-!
# Pure-Kernel Exact Finite Census (`MORQ71Mathlib.FiniteCensus`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Bridges Mathlib's `indep3Finset n`, `I3 n`, `rothNumberNat n`, and the extremizer count `M3 n`
to depth-`n` binary divide-and-conquer bitmask evaluators via an explicit bijection
`maskToFinset n : range (2^n) → powerset (range n)`, then verifies the exact
`(r_3(n), I_3(n), M_3(n))` census for `n = 1..8` (OEIS A051013: `2, 4, 7, 13, 23, 40, 65, 106`)
strictly inside the pure Lean 4 kernel (`decide`, zero `native_decide`, default `maxRecDepth`).
-/

@[expose] public section

namespace MORQ71

open Finset

/-- Number of maximum-size 3-AP-free subsets of `{0, ..., n - 1}`. -/
noncomputable def M3 (n : ℕ) : ℕ :=
  ((indep3Finset n).filter (fun A => A.card = rothNumberNat n)).card

/-- Decode bitmask `m` into a subset of `{0, ..., n - 1}`. -/
def maskToFinset (n m : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => m.testBit i)

/-- Fast computable bitmask cardinality on `{0, ..., n - 1}`. -/
def maskCard (n m : ℕ) : ℕ :=
  ((List.range n).filter (fun i => m.testBit i)).length

/-- Check that bitmask `m` has no nontrivial 3-AP starting at `a` inside `{0, ..., n - 1}`. -/
def maskHasNoAPFrom (n m a : ℕ) : Bool :=
  (List.range' 1 ((n - 1 - a) / 2)).all fun d =>
    !(m.testBit a && m.testBit (a + d) && m.testBit (a + 2 * d))

/-- Fast computable 3-AP-free predicate on bitmasks in `[0, 2^n)`. -/
def maskThreeAPFree (n m : ℕ) : Bool :=
  (List.range n).all fun a => maskHasNoAPFrom n m a

/-- Depth-`k` binary divide-and-conquer counter of 3-AP-free masks in `[lo, lo + 2^k)`. -/
def countMasksTree (n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if maskThreeAPFree n lo then 1 else 0
  | k + 1, lo => countMasksTree n k lo + countMasksTree n k (lo + 2 ^ k)

/-- Depth-`k` binary divide-and-conquer maximum cardinality over 3-AP-free masks in `[lo, lo + 2^k)`. -/
def maxMaskCardTree (n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if maskThreeAPFree n lo then maskCard n lo else 0
  | k + 1, lo => max (maxMaskCardTree n k lo) (maxMaskCardTree n k (lo + 2 ^ k))

/-- Depth-`k` binary divide-and-conquer counter of 3-AP-free masks of exact size `r` in `[lo, lo + 2^k)`. -/
def countMaxMasksTree (n r : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if maskThreeAPFree n lo && (maskCard n lo == r) then 1 else 0
  | k + 1, lo => countMaxMasksTree n r k lo + countMaxMasksTree n r k (lo + 2 ^ k)

/-- Computable exact count of 3-AP-free bitmasks in `[0, 2^n)`. -/
def countMasks3 (n : ℕ) : ℕ := countMasksTree n n 0

/-- Computable maximum cardinality among 3-AP-free bitmasks in `[0, 2^n)`. -/
def maxMaskCard3 (n : ℕ) : ℕ := maxMaskCardTree n n 0

/-- Computable count of maximum-size 3-AP-free bitmasks in `[0, 2^n)`. -/
def countMaxMasks3 (n : ℕ) : ℕ := countMaxMasksTree n (maxMaskCard3 n) n 0

theorem mem_maskToFinset {n m i : ℕ} :
    i ∈ maskToFinset n m ↔ i < n ∧ m.testBit i = true := by
  simp [maskToFinset]

theorem maskToFinset_subset (n m : ℕ) : maskToFinset n m ⊆ Finset.range n :=
  Finset.filter_subset _ _

theorem maskCard_eq_card (n m : ℕ) : maskCard n m = (maskToFinset n m).card := by
  unfold maskCard maskToFinset
  rw [Finset.range_eq_Ico]
  have h1 : (Finset.Ico 0 n).filter (fun i => m.testBit i = true) =
      ((List.range n).filter (fun i => m.testBit i)).toFinset := by
    ext i
    simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

theorem maskToFinset_injOn (n : ℕ) :
    Set.InjOn (maskToFinset n) (Finset.range (2 ^ n) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hiff : i ∈ maskToFinset n m₁ ↔ i ∈ maskToFinset n m₂ := by rw [heq]
    simp only [mem_maskToFinset, hi, true_and] at hiff
    cases h1 : m₁.testBit i <;> cases h2 : m₂.testBit i <;> simp_all
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ hle)]

theorem maskToFinset_surj (n : ℕ) :
    ∀ A ⊆ Finset.range n, ∃ m < 2 ^ n, maskToFinset n m = A := by
  induction n with
  | zero =>
    intro A hA
    refine ⟨0, by norm_num, ?_⟩
    ext i
    simp only [mem_maskToFinset, Nat.not_lt_zero, false_and, false_iff]
    intro hi
    have := hA hi
    simp at this
  | succ n ih =>
    intro A hA
    let A' := A.erase n
    have hA' : A' ⊆ Finset.range n := by
      intro i hi
      have hmem := Finset.mem_erase.1 hi
      have hlt := Finset.mem_range.1 (hA hmem.2)
      exact Finset.mem_range.2 (by omega)
    obtain ⟨m, hm, hm_eq⟩ := ih A' hA'
    by_cases hnA : n ∈ A
    · refine ⟨m ||| 2 ^ n, ?_, ?_⟩
      · have h1 : m < 2 ^ (n + 1) :=
          hm.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
        have h2 : 2 ^ n < 2 ^ (n + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
        exact Nat.or_lt_two_pow h1 h2
      · ext i
        rw [mem_maskToFinset, Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hin : i = n
        · subst hin
          simp [hnA]
        · have hne : decide (n = i) = false := decide_eq_false (Ne.symm hin)
          rw [hne, Bool.or_false]
          constructor
          · rintro ⟨hlt, hbit⟩
            have hi' : i < n := by omega
            have : i ∈ maskToFinset n m := mem_maskToFinset.2 ⟨hi', hbit⟩
            rw [hm_eq] at this
            exact (Finset.mem_erase.1 this).2
          · intro hiA
            have hlt : i < n + 1 := Finset.mem_range.1 (hA hiA)
            have hiA' : i ∈ A' := Finset.mem_erase.2 ⟨hin, hiA⟩
            rw [← hm_eq, mem_maskToFinset] at hiA'
            exact ⟨hlt, hiA'.2⟩
    · refine ⟨m, hm.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)), ?_⟩
      ext i
      rw [mem_maskToFinset]
      by_cases hin : i = n
      · subst hin
        simp [hnA, Nat.testBit_lt_two_pow hm]
      · constructor
        · rintro ⟨hlt, hbit⟩
          have hi' : i < n := by omega
          have : i ∈ maskToFinset n m := mem_maskToFinset.2 ⟨hi', hbit⟩
          rw [hm_eq] at this
          exact (Finset.mem_erase.1 this).2
        · intro hiA
          have hlt : i < n + 1 := Finset.mem_range.1 (hA hiA)
          have hiA' : i ∈ A' := Finset.mem_erase.2 ⟨hin, hiA⟩
          rw [← hm_eq, mem_maskToFinset] at hiA'
          exact ⟨hlt, hiA'.2⟩

theorem maskThreeAPFree_iff (n m : ℕ) :
    maskThreeAPFree n m = true ↔ ThreeAPFree ((maskToFinset n m : Finset ℕ) : Set ℕ) := by
  unfold maskThreeAPFree maskHasNoAPFrom
  simp only [List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.not_eq_true',
             Bool.and_eq_false_iff]
  constructor
  · intro h x hx y hy z hz hxyz
    simp only [Finset.mem_coe, mem_maskToFinset] at hx hy hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let d := y - x
      have hd1 : 1 ≤ d := by omega
      have hd2 : d < 1 + (n - 1 - x) / 2 := by omega
      have hspec := h x hx.1 d ⟨hd1, hd2⟩
      have hy_eq : x + d = y := by omega
      have hz_eq : x + 2 * d = z := by omega
      rw [hy_eq, hz_eq] at hspec
      rcases hspec with (h1 | h2) | h3
      · exact absurd hx.2 (by simp [h1])
      · exact absurd hy.2 (by simp [h2])
      · exact absurd hz.2 (by simp [h3])
    · let d := y - z
      have hd1 : 1 ≤ d := by omega
      have hd2 : d < 1 + (n - 1 - z) / 2 := by omega
      have hspec := h z hz.1 d ⟨hd1, hd2⟩
      have hy_eq : z + d = y := by omega
      have hx_eq : z + 2 * d = x := by omega
      rw [hy_eq, hx_eq] at hspec
      rcases hspec with (h1 | h2) | h3
      · exact absurd hz.2 (by simp [h1])
      · exact absurd hy.2 (by simp [h2])
      · exact absurd hx.2 (by simp [h3])
  · intro hfree a ha d ⟨hd1, hd2⟩
    by_contra hnot
    push Not at hnot
    have ha_bit : m.testBit a = true := by
      cases hb : m.testBit a <;> simp_all
    have hb_bit : m.testBit (a + d) = true := by
      cases hb : m.testBit (a + d) <;> simp_all
    have hc_bit : m.testBit (a + 2 * d) = true := by
      cases hb : m.testBit (a + 2 * d) <;> simp_all
    have hlt1 : a + d < n := by omega
    have hlt2 : a + 2 * d < n := by omega
    have ha_mem : a ∈ (maskToFinset n m : Set ℕ) := by
      rw [Finset.mem_coe, mem_maskToFinset]; exact ⟨ha, ha_bit⟩
    have hb_mem : a + d ∈ (maskToFinset n m : Set ℕ) := by
      rw [Finset.mem_coe, mem_maskToFinset]; exact ⟨hlt1, hb_bit⟩
    have hc_mem : a + 2 * d ∈ (maskToFinset n m : Set ℕ) := by
      rw [Finset.mem_coe, mem_maskToFinset]; exact ⟨hlt2, hc_bit⟩
    have heq := hfree ha_mem hb_mem hc_mem (by omega)
    omega

private theorem Ico_split_pow (lo k : ℕ) :
    Finset.Ico lo (lo + 2 ^ (k + 1)) =
      Finset.Ico lo (lo + 2 ^ k) ∪ Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k) := by
  have h1 : lo + 2 ^ (k + 1) = lo + 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  rw [h1]
  exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right lo (2 ^ k))
    (Nat.le_add_right (lo + 2 ^ k) (2 ^ k))).symm

private theorem Ico_split_disjoint (lo k : ℕ) :
    Disjoint (Finset.Ico lo (lo + 2 ^ k)) (Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Ico] at hx1 hx2
  omega

private theorem countMasksTree_eq (n k lo : ℕ) :
    countMasksTree n k lo =
      ((Finset.Ico lo (lo + 2 ^ k)).filter (fun m => maskThreeAPFree n m = true)).card := by
  induction k generalizing lo with
  | zero =>
    unfold countMasksTree
    have hIco : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco, Finset.filter_singleton]
    by_cases h : maskThreeAPFree n lo = true <;> simp [h]
  | succ k ih =>
    unfold countMasksTree
    rw [Ico_split_pow lo k, Finset.filter_union,
        Finset.card_union_of_disjoint
          ((Ico_split_disjoint lo k).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih lo, ih (lo + 2 ^ k)]

private theorem maxMaskCardTree_eq (n k lo : ℕ) :
    maxMaskCardTree n k lo =
      ((Finset.Ico lo (lo + 2 ^ k)).filter (fun m => maskThreeAPFree n m = true)).sup
        (maskCard n) := by
  induction k generalizing lo with
  | zero =>
    unfold maxMaskCardTree
    have hIco : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco, Finset.filter_singleton]
    by_cases h : maskThreeAPFree n lo = true <;> simp [h]
  | succ k ih =>
    unfold maxMaskCardTree
    rw [Ico_split_pow lo k, Finset.filter_union, Finset.sup_union, ih lo, ih (lo + 2 ^ k)]

private theorem countMaxMasksTree_eq (n r k lo : ℕ) :
    countMaxMasksTree n r k lo =
      ((Finset.Ico lo (lo + 2 ^ k)).filter
        (fun m => maskThreeAPFree n m = true ∧ maskCard n m = r)).card := by
  induction k generalizing lo with
  | zero =>
    unfold countMaxMasksTree
    have hIco : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco, Finset.filter_singleton]
    by_cases h1 : maskThreeAPFree n lo = true <;> by_cases h2 : maskCard n lo = r <;> simp [h1, h2]
  | succ k ih =>
    unfold countMaxMasksTree
    rw [Ico_split_pow lo k, Finset.filter_union,
        Finset.card_union_of_disjoint
          ((Ico_split_disjoint lo k).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih lo, ih (lo + 2 ^ k)]

private def validMaskFinset (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter (fun m => maskThreeAPFree n m = true)

private theorem image_validMaskFinset (n : ℕ) :
    (validMaskFinset n).image (maskToFinset n) = indep3Finset n := by
  ext A
  simp only [Finset.mem_image, validMaskFinset, Finset.mem_filter, Finset.mem_range,
             mem_indep3Finset]
  constructor
  · rintro ⟨m, ⟨_, hfree⟩, rfl⟩
    exact ⟨maskToFinset_subset n m, (maskThreeAPFree_iff n m).1 hfree⟩
  · rintro ⟨hAsub, hAfree⟩
    obtain ⟨m, hm, rfl⟩ := maskToFinset_surj n A hAsub
    exact ⟨m, ⟨hm, (maskThreeAPFree_iff n m).2 hAfree⟩, rfl⟩

theorem I3_eq_countMasks3 (n : ℕ) : I3 n = countMasks3 n := by
  unfold I3 countMasks3
  rw [← image_validMaskFinset n]
  have hinj : Set.InjOn (maskToFinset n) (validMaskFinset n : Set ℕ) :=
    (maskToFinset_injOn n).mono (by
      intro m hm
      rw [Finset.mem_coe] at hm ⊢
      exact (Finset.mem_filter.1 hm).1)
  rw [Finset.card_image_of_injOn hinj, countMasksTree_eq]
  simp [validMaskFinset]

theorem rothNumberNat_eq_sup_indep3 (n : ℕ) :
    rothNumberNat n = (indep3Finset n).sup Finset.card := by
  apply le_antisymm
  · obtain ⟨A, hAsub, hAcard, hAfree⟩ := rothNumberNat_spec n
    rw [← hAcard]
    exact Finset.le_sup (f := Finset.card) (mem_indep3Finset.2 ⟨hAsub, hAfree⟩)
  · refine Finset.sup_le fun A hA => ?_
    rw [mem_indep3Finset] at hA
    exact hA.2.le_addRothNumber hA.1

theorem rothNumberNat_eq_maxMaskCard3 (n : ℕ) :
    rothNumberNat n = maxMaskCard3 n := by
  rw [rothNumberNat_eq_sup_indep3, ← image_validMaskFinset n, Finset.sup_image]
  unfold maxMaskCard3
  rw [maxMaskCardTree_eq]
  have hEq : validMaskFinset n =
      (Finset.Ico 0 (0 + 2 ^ n)).filter (fun m => maskThreeAPFree n m = true) := by
    simp [validMaskFinset]
  rw [hEq]
  refine Finset.sup_congr rfl fun m _ => ?_
  exact (maskCard_eq_card n m).symm

theorem M3_eq_countMaxMasks3 (n : ℕ) : M3 n = countMaxMasks3 n := by
  unfold M3 countMaxMasks3
  rw [rothNumberNat_eq_maxMaskCard3 n]
  let r := maxMaskCard3 n
  let S := (validMaskFinset n).filter (fun m => maskCard n m = r)
  have hImg : S.image (maskToFinset n) = (indep3Finset n).filter (fun A => A.card = r) := by
    ext A
    simp only [Finset.mem_image, S, validMaskFinset, Finset.mem_filter, Finset.mem_range,
               mem_indep3Finset]
    constructor
    · rintro ⟨m, ⟨⟨_, hfree⟩, hcard⟩, rfl⟩
      exact ⟨⟨maskToFinset_subset n m, (maskThreeAPFree_iff n m).1 hfree⟩,
             by rw [← maskCard_eq_card, hcard]⟩
    · rintro ⟨⟨hAsub, hAfree⟩, hAcard⟩
      obtain ⟨m, hm, rfl⟩ := maskToFinset_surj n A hAsub
      exact ⟨m, ⟨⟨hm, (maskThreeAPFree_iff n m).2 hAfree⟩,
                 by rw [maskCard_eq_card, hAcard]⟩, rfl⟩
  rw [← hImg]
  have hinj : Set.InjOn (maskToFinset n) (S : Set ℕ) :=
    (maskToFinset_injOn n).mono (by
      intro m hm
      rw [Finset.mem_coe] at hm ⊢
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).1)
  rw [Finset.card_image_of_injOn hinj, countMaxMasksTree_eq]
  congr 1
  ext m
  simp [S, r, validMaskFinset, and_assoc]

/-- Pure-kernel exact census of `(r_3(n), I_3(n), M_3(n))` for `n = 1..8`
(OEIS A051013: `2, 4, 7, 13, 23, 40, 65, 106`), verified strictly by `decide`
without `native_decide` and within default `maxRecDepth`. -/
theorem exact_census_n1_to_8 :
    (rothNumberNat 1 = 1 ∧ I3 1 = 2 ∧ M3 1 = 1) ∧
    (rothNumberNat 2 = 2 ∧ I3 2 = 4 ∧ M3 2 = 1) ∧
    (rothNumberNat 3 = 2 ∧ I3 3 = 7 ∧ M3 3 = 3) ∧
    (rothNumberNat 4 = 3 ∧ I3 4 = 13 ∧ M3 4 = 2) ∧
    (rothNumberNat 5 = 4 ∧ I3 5 = 23 ∧ M3 5 = 1) ∧
    (rothNumberNat 6 = 4 ∧ I3 6 = 40 ∧ M3 6 = 4) ∧
    (rothNumberNat 7 = 4 ∧ I3 7 = 65 ∧ M3 7 = 10) ∧
    (rothNumberNat 8 = 4 ∧ I3 8 = 106 ∧ M3 8 = 25) := by
  simp only [rothNumberNat_eq_maxMaskCard3, I3_eq_countMasks3, M3_eq_countMaxMasks3]
  decide

theorem rothNumberNat_5 : rothNumberNat 5 = 4 := exact_census_n1_to_8.2.2.2.2.1.1
theorem I3_5 : I3 5 = 23 := exact_census_n1_to_8.2.2.2.2.1.2.1
theorem M3_5 : M3 5 = 1 := exact_census_n1_to_8.2.2.2.2.1.2.2
theorem rothNumberNat_8 : rothNumberNat 8 = 4 := exact_census_n1_to_8.2.2.2.2.2.2.2.1
theorem I3_8 : I3 8 = 106 := exact_census_n1_to_8.2.2.2.2.2.2.2.2.1
theorem M3_8 : M3 8 = 25 := exact_census_n1_to_8.2.2.2.2.2.2.2.2.2

end MORQ71
