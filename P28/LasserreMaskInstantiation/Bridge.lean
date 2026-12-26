import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic
import LasserreUniversalBarrier
import Absorption
import UnconditionalLasserre.Constants
import UnconditionalLasserre.MainBarrier
import LasserreMaskInstantiation.RationalPanels

namespace LasserreMaskInstantiation

open scoped BigOperators
open LasserreUniversalBarrier
open LasserreMask
open UnconditionalLasserre

/-!
# Bridge Between Verbatim `LasserreUniversalBarrier` / `Absorption` and `UnconditionalLasserre`

Maps strictly increasing `List ℕ` subsets of `[0, N)` bijectively onto subsets of
`V = (Finset.range N).image (embZMod q)` in `Fin 1 → ZMod q` (for prime `q ≥ 2 * N + 3`),
clears the common rational denominator `D = commonDenom q r > 0`, and constructs both:
- `muUnmasked q r N : List ℕ → ℤ` (exact integer unmasked reference moment function)
- `muMasked q r N : List ℕ → ℤ` (exact integer 3-AP-masked moment function)
-/

section EmbeddingBridge

/-- Canonical embedding `[0, N) → (Fin 1 → ZMod q)`. -/
def embZMod (q : ℕ) (m : ℕ) : Fin 1 → ZMod q := fun _ => (m : ZMod q)

lemma embZMod_injOn {q N : ℕ} (hq : 2 * N + 3 ≤ q) :
    Set.InjOn (embZMod q) (Finset.range N : Set ℕ) := by
  intro a ha b hb heq
  have haN : a < N := Finset.mem_range.mp ha
  have hbN : b < N := Finset.mem_range.mp hb
  have hmod : (a : ZMod q) = (b : ZMod q) := congrFun heq 0
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact hval

/-- Image of a `List ℕ` in `Fin 1 → ZMod q`. -/
def listImg (q : ℕ) (U : List ℕ) : Finset (Fin 1 → ZMod q) :=
  U.toFinset.image (embZMod q)

lemma listImg_nil (q : ℕ) : listImg q [] = ∅ := by
  simp [listImg]

lemma listImg_singleton (q m : ℕ) : listImg q [m] = {embZMod q m} := by
  simp [listImg]

lemma listImg_unionSorted (q : ℕ) (I J : List ℕ) :
    listImg q (unionSorted I J) = listImg q I ∪ listImg q J := by
  ext v
  simp only [listImg, Finset.mem_image, List.mem_toFinset, mem_unionSorted_iff, Finset.mem_union]
  constructor
  · rintro ⟨x, hxI | hxJ, rfl⟩
    · exact Or.inl ⟨x, hxI, rfl⟩
    · exact Or.inr ⟨x, hxJ, rfl⟩
  · rintro (⟨x, hxI, rfl⟩ | ⟨x, hxJ, rfl⟩)
    · exact ⟨x, Or.inl hxI, rfl⟩
    · exact ⟨x, Or.inr hxJ, rfl⟩

/-- Monotonicity in progression length: any `k`-AP (`k ≥ 3`) contains a 3-AP. -/
lemma hasKAP_three_of_hasKAP {k : ℕ} (hk : 3 ≤ k) {U : List ℕ} (h : hasKAP k U = true) :
    hasKAP 3 U = true := by
  simp only [hasKAP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hasAPFrom, List.all_eq_true, List.contains_iff_mem, List.mem_range] at h ⊢
  obtain ⟨a, ha, b, hb, hab, hsteps⟩ := h
  exact ⟨a, ha, b, hb, hab, fun t ht => hsteps t (by omega)⟩

/-- Exact equivalence between `hasKAP 3 U = true` (in `ℕ`) and `has3AP (listImg q U)` (in `ZMod q`)
    whenever all elements of `U` lie in `[0, N)` and `q ≥ 2 * N + 3` (no modular wraparound). -/
lemma hasKAP_three_iff_has3AP {q N : ℕ} (hq : 2 * N + 3 ≤ q) {U : List ℕ}
    (hU : ∀ x ∈ U, x < N) :
    hasKAP 3 U = true ↔ has3AP (listImg q U) := by
  have hinj := embZMod_injOn hq
  constructor
  · intro hkap
    simp only [hasKAP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      hasAPFrom, List.all_eq_true, List.contains_iff_mem, List.mem_range] at hkap
    obtain ⟨a, ha, b, hb, hab, hsteps⟩ := hkap
    have hc : a + 2 * (b - a) ∈ U := hsteps 2 (by omega)
    set c := a + 2 * (b - a)
    have haN : a < N := hU a ha
    have hbN : b < N := hU b hb
    have hcN : c < N := hU c hc
    have hmem : ∀ x ∈ U, embZMod q x ∈ listImg q U := fun x hx =>
      Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    refine ⟨embZMod q a, hmem a ha, embZMod q b, hmem b hb, embZMod q c, hmem c hc,
      ?_, ?_, ?_, ?_⟩
    · intro h; have := hinj (Finset.mem_range.mpr haN) (Finset.mem_range.mpr hbN) h; omega
    · intro h; have := hinj (Finset.mem_range.mpr haN) (Finset.mem_range.mpr hcN) h; omega
    · intro h; have := hinj (Finset.mem_range.mpr hbN) (Finset.mem_range.mpr hcN) h; omega
    · funext _
      simp only [embZMod, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat]
      have hnat : a + c = 2 * b := by omega
      have hcast : ((a + c : ℕ) : ZMod q) = ((2 * b : ℕ) : ZMod q) := congrArg Nat.cast hnat
      simpa [Nat.cast_add, Nat.cast_mul] using hcast
  · rintro ⟨u, hu, v, hv, w, hw, huv, huw, hvw, hap⟩
    rcases Finset.mem_image.mp hu with ⟨a, haF, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hbF, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨c, hcF, rfl⟩
    have ha : a ∈ U := List.mem_toFinset.mp haF
    have hb : b ∈ U := List.mem_toFinset.mp hbF
    have hc : c ∈ U := List.mem_toFinset.mp hcF
    have haN : a < N := hU a ha
    have hbN : b < N := hU b hb
    have hcN : c < N := hU c hc
    have hab_ne : a ≠ b := fun h => huv (by rw [h])
    have hmod : ((a + c : ℕ) : ZMod q) = ((2 * b : ℕ) : ZMod q) := by
      have h0 := congrFun hap 0
      simp only [embZMod, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat] at h0
      simpa [Nat.cast_add, Nat.cast_mul] using h0
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    simp only [hasKAP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      hasAPFrom, List.all_eq_true, List.contains_iff_mem, List.mem_range]
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨a, ha, b, hb, hlt, fun t ht => ?_⟩
      interval_cases t
      · simpa using ha
      · have : a + 1 * (b - a) = b := by omega
        rwa [this]
      · have : a + 2 * (b - a) = c := by omega
        rwa [this]
    · have hcb : c < b := by omega
      refine ⟨c, hc, b, hb, hcb, fun t ht => ?_⟩
      interval_cases t
      · simpa using hc
      · have : c + 1 * (b - c) = b := by omega
        rwa [this]
      · have : c + 2 * (b - c) = a := by omega
        rwa [this]

lemma hasKAP_nil (k : ℕ) : hasKAP k [] = false := by
  simp [hasKAP]

lemma hasKAP_singleton (k m : ℕ) : hasKAP k [m] = false := by
  simp [hasKAP]

/-- Two strictly increasing `List ℕ`s with the same membership are equal. -/
lemma eq_of_pairwise_lt_of_mem_iff {I J : List ℕ}
    (hI : I.Pairwise (· < ·)) (hJ : J.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ I ↔ x ∈ J) : I = J := by
  have h1 : I.Sublist J := (pairwise_sublist_iff_subset hI hJ).mpr (fun x hx => (hmem x).mp hx)
  have h2 : J.Sublist I := (pairwise_sublist_iff_subset hJ hI).mpr (fun x hx => (hmem x).mpr hx)
  exact h1.antisymm h2

/-- Convert a subset `S ⊆ (Finset.range N).image (embZMod q)` back to its canonical sorted `List ℕ`. -/
noncomputable def finsetToSortedList (q N : ℕ) (S : Finset (Fin 1 → ZMod q)) : List ℕ :=
  ((Finset.range N).filter (fun m => embZMod q m ∈ S)).sort (· ≤ ·)

lemma mem_finsetToSortedList_iff (q N : ℕ) (S : Finset (Fin 1 → ZMod q)) (m : ℕ) :
    m ∈ finsetToSortedList q N S ↔ m < N ∧ embZMod q m ∈ S := by
  unfold finsetToSortedList
  simp [Finset.mem_sort, Finset.mem_filter, Finset.mem_range]

lemma finsetToSortedList_pairwise_lt (q N : ℕ) (S : Finset (Fin 1 → ZMod q)) :
    (finsetToSortedList q N S).Pairwise (· < ·) := by
  unfold finsetToSortedList
  have hle : (((Finset.range N).filter (fun m => embZMod q m ∈ S)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have hnd : (((Finset.range N).filter (fun m => embZMod q m ∈ S)).sort (· ≤ ·)).Nodup :=
    Finset.sort_nodup _ _
  exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)

lemma finsetToSortedList_listImg {q N r : ℕ} (hq : 2 * N + 3 ≤ q) {I : List ℕ}
    (hI : I ∈ subsetsLe N r) :
    finsetToSortedList q N (listImg q I) = I := by
  have hIspec := mem_subsetsLe_iff.mp hI
  have hinj := embZMod_injOn hq
  apply eq_of_pairwise_lt_of_mem_iff (finsetToSortedList_pairwise_lt q N _) hIspec.2.1
  intro m
  rw [mem_finsetToSortedList_iff]
  simp only [listImg, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨hmN, x, hxI, hx_eq⟩
    have hxN : x < N := hIspec.2.2 x hxI
    have := hinj (Finset.mem_range.mpr hxN) (Finset.mem_range.mpr hmN) hx_eq
    rwa [← this]
  · intro hmI
    exact ⟨hIspec.2.2 m hmI, m, hmI, rfl⟩

lemma listImg_finsetToSortedList {q N : ℕ} {S : Finset (Fin 1 → ZMod q)}
    (hSV : S ⊆ (Finset.range N).image (embZMod q)) :
    listImg q (finsetToSortedList q N S) = S := by
  ext v
  simp only [listImg, Finset.mem_image, List.mem_toFinset, mem_finsetToSortedList_iff]
  constructor
  · rintro ⟨m, ⟨_, hmS⟩, rfl⟩; exact hmS
  · intro hvS
    rcases Finset.mem_image.mp (hSV hvS) with ⟨m, hmR, rfl⟩
    exact ⟨m, ⟨Finset.mem_range.mp hmR, hvS⟩, rfl⟩

lemma finsetToSortedList_mem_subsetsLe {q N r : ℕ} (hq : 2 * N + 3 ≤ q)
    {S : Finset (Fin 1 → ZMod q)}
    (hS : S ∈ ((Finset.range N).image (embZMod q)).powerset.filter (fun T => T.card ≤ r)) :
    finsetToSortedList q N S ∈ subsetsLe N r := by
  have hSV : S ⊆ (Finset.range N).image (embZMod q) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSr : S.card ≤ r := (Finset.mem_filter.mp hS).2
  rw [mem_subsetsLe_iff]
  refine ⟨?_, finsetToSortedList_pairwise_lt q N S, fun x hx => (mem_finsetToSortedList_iff q N S x).mp hx |>.1⟩
  have hF : ((Finset.range N).filter (fun m => embZMod q m ∈ S)).card = S.card := by
    have himg : ((Finset.range N).filter (fun m => embZMod q m ∈ S)).image (embZMod q) = S := by
      have h := listImg_finsetToSortedList hSV
      unfold listImg finsetToSortedList at h
      convert h using 2
      ext m; simp
    calc ((Finset.range N).filter (fun m => embZMod q m ∈ S)).card
        = (((Finset.range N).filter (fun m => embZMod q m ∈ S)).image (embZMod q)).card :=
          (Finset.card_image_of_injOn ((embZMod_injOn hq).mono (Finset.filter_subset _ _))).symm
      _ = S.card := by rw [himg]
  unfold finsetToSortedList
  rw [Finset.length_sort, hF]
  exact hSr

/-- Convert `sumList` over a `Nodup` list to a `Finset.sum` over `L.toFinset`. -/
lemma sumList_eq_finset_sum {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) (f : α → ℤ) :
    sumList L f = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [sumList_cons, List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

end EmbeddingBridge

section IntegerMoments

/-- Common positive integer denominator clearing `rawMoment (q := q) (n := 1) r S` for ALL `S`. -/
noncomputable def commonDenom (q r : ℕ) [Fact q.Prime] : ℕ :=
  Finset.univ.lcm (fun S : Finset (Fin 1 → ZMod q) => (rawMoment (q := q) (n := 1) r S).den)

lemma commonDenom_pos (q r : ℕ) [Fact q.Prime] : 0 < commonDenom q r := by
  apply Nat.pos_of_ne_zero
  unfold commonDenom
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨S, _, hS0⟩
  exact (rawMoment (q := q) (n := 1) r S).den_nz hS0

lemma rawMoment_den_dvd_commonDenom (q r : ℕ) [Fact q.Prime] (S : Finset (Fin 1 → ZMod q)) :
    (rawMoment (q := q) (n := 1) r S).den ∣ commonDenom q r :=
  Finset.dvd_lcm (Finset.mem_univ S)

/-- If `x.den ∣ D`, then `(D : ℚ) * x` is an exact integer (cast of its numerator). -/
lemma rat_mul_denom_num_eq (x : ℚ) {D : ℕ} (hdvd : x.den ∣ D) :
    (((D : ℚ) * x).num : ℚ) = (D : ℚ) * x := by
  rcases hdvd with ⟨k, rfl⟩
  have hval : ((x.den * k : ℕ) : ℚ) * x = (((k : ℤ) * x.num : ℤ) : ℚ) := by
    have hx : (x.den : ℚ) * x = (x.num : ℚ) := by
      have hne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hnd := Rat.num_div_den x
      calc (x.den : ℚ) * x = (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) :=
            congrArg ((x.den : ℚ) * ·) hnd.symm
        _ = (x.num : ℚ) := mul_div_cancel₀ _ hne
    push_cast
    calc ((x.den : ℚ) * (k : ℚ)) * x = (k : ℚ) * ((x.den : ℚ) * x) := by ring
      _ = (k : ℚ) * (x.num : ℚ) := by rw [hx]
  rw [hval, Rat.num_intCast]

/-- Exact integer unmasked moment function on `List ℕ` at scale `D = commonDenom q r`. -/
noncomputable def muUnmasked (q r N : ℕ) [Fact q.Prime] (U : List ℕ) : ℤ := by
  classical
  exact if (∀ x ∈ U, x < N) ∧ U.length ≤ 2 * r then
    ((commonDenom q r : ℚ) * rawMoment (q := q) (n := 1) r (listImg q U)).num
  else 0

/-- Exact integer 3-AP-masked moment function on `List ℕ` at scale `D = commonDenom q r`. -/
noncomputable def muMasked (q r N : ℕ) [Fact q.Prime] (U : List ℕ) : ℤ := by
  classical
  exact if (∀ x ∈ U, x < N) ∧ U.length ≤ 2 * r ∧ hasKAP 3 U = false then
    ((commonDenom q r : ℚ) * rawMoment (q := q) (n := 1) r (listImg q U)).num
  else 0

lemma muUnmasked_cast_rat {q r N : ℕ} [Fact q.Prime] {U : List ℕ}
    (hU : ∀ x ∈ U, x < N) (hlen : U.length ≤ 2 * r) :
    (muUnmasked q r N U : ℚ) =
      (commonDenom q r : ℚ) * rawMoment (q := q) (n := 1) r (listImg q U) := by
  classical
  unfold muUnmasked
  split_ifs with h
  · exact rat_mul_denom_num_eq _ (rawMoment_den_dvd_commonDenom q r _)
  · exact absurd ⟨hU, hlen⟩ h

lemma muMasked_cast_rat {q r N : ℕ} [Fact q.Prime] (hq : 2 * N + 3 ≤ q) {U : List ℕ}
    (hU : ∀ x ∈ U, x < N) (hlen : U.length ≤ 2 * r) :
    (muMasked q r N U : ℚ) =
      (commonDenom q r : ℚ) * maskedMoment (q := q) (n := 1) r (listImg q U) := by
  classical
  unfold muMasked maskedMoment
  by_cases h3 : hasKAP 3 U = true
  · have h3ap : has3AP (listImg q U) := (hasKAP_three_iff_has3AP hq hU).mp h3
    simp [h3, h3ap]
  · have h3f : hasKAP 3 U = false := Bool.eq_false_iff.mpr h3
    have hn3ap : ¬ has3AP (listImg q U) := fun h => h3 ((hasKAP_three_iff_has3AP hq hU).mpr h)
    simp only [hn3ap, ↓reduceIte]
    split_ifs with h1
    · exact rat_mul_denom_num_eq _ (rawMoment_den_dvd_commonDenom q r _)
    · exact absurd ⟨hU, hlen, h3f⟩ h1

lemma muMasked_empty {q r N : ℕ} [Fact q.Prime] (hq : 2 * N + 3 ≤ q) :
    muMasked q r N [] = (commonDenom q r : ℤ) := by
  have hQ : (muMasked q r N [] : ℚ) = (commonDenom q r : ℚ) := by
    rw [muMasked_cast_rat hq (fun _ hx => by cases hx) (by simp), listImg_nil,
        maskedMoment_empty r, mul_one]
  exact_mod_cast hQ

lemma muMasked_nonneg {q r N : ℕ} [Fact q.Prime] (hr : 1 ≤ r) (U : List ℕ) :
    0 ≤ muMasked q r N U := by
  classical
  unfold muMasked
  split_ifs with h
  · have hQ : (0 : ℚ) ≤ (((commonDenom q r : ℚ) * rawMoment (q := q) (n := 1) r (listImg q U)).num : ℚ) := by
      rw [rat_mul_denom_num_eq _ (rawMoment_den_dvd_commonDenom q r _)]
      have hraw_nn : (0 : ℝ) ≤ (rawMoment (q := q) (n := 1) r (listImg q U) : ℝ) := by
        rw [rawMoment_eq]
        refine expectAll_nonneg r _ (fun t ζ ω => Finset.prod_nonneg (fun v _ => ?_))
        unfold uProfile
        have hp : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
        have hf := (fProfile_bounds hr t ζ ω v).1
        nlinarith
      have hraw_q : (0 : ℚ) ≤ rawMoment (q := q) (n := 1) r (listImg q U) := by exact_mod_cast hraw_nn
      exact mul_nonneg (Nat.cast_nonneg _) hraw_q
    exact_mod_cast hQ
  · exact le_rfl

lemma muMasked_zero_of_hasKAP {q r N k : ℕ} [Fact q.Prime] (hk : 3 ≤ k)
    (U : List ℕ) (hkap : hasKAP k U = true) :
    muMasked q r N U = 0 := by
  classical
  have h3 : hasKAP 3 U = true := hasKAP_three_of_hasKAP hk hkap
  unfold muMasked
  simp [h3]

lemma muMasked_singleton_eq {q r N : ℕ} [Fact q.Prime] (hr : 1 ≤ r) (hq : 2 * N + 3 ≤ q)
    {i : ℕ} (hi : i < N) :
    16 * (C_const r : ℤ) ^ 2 * muMasked q r N [i] = 3 * (commonDenom q r : ℤ) := by
  have hQ : (16 * (C_const r : ℤ) ^ 2 * muMasked q r N [i] : ℚ) = (3 * (commonDenom q r : ℤ) : ℚ) := by
    push_cast
    rw [muMasked_cast_rat hq (by intro x hx; simp at hx; omega) (by simp; omega),
        listImg_singleton, maskedMoment_singleton hr]
    unfold c_rat p_rat
    have hCne : (C_const r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (C_const_pos hr))
    field_simp [hCne]
    ring
  exact_mod_cast hQ

/-- Transport an integer vector `v : List ℕ → ℤ` to a 3-AP-active rational vector on `Fin 1 → ZMod q`. -/
noncomputable def liftVecActive (q N : ℕ) (v : List ℕ → ℤ) (S : Finset (Fin 1 → ZMod q)) : ℚ := by
  classical
  exact if S ⊆ (Finset.range N).image (embZMod q) ∧ ¬ has3AP S then
    (v (finsetToSortedList q N S) : ℚ)
  else 0

lemma liftVecActive_zero_of_has3AP (q N : ℕ) (v : List ℕ → ℤ) (S : Finset (Fin 1 → ZMod q))
    (hS : has3AP S) :
    liftVecActive q N v S = 0 := by
  classical
  unfold liftVecActive
  simp [hS]

lemma liftVecActive_listImg {q N r : ℕ} (hq : 2 * N + 3 ≤ q) (v : List ℕ → ℤ)
    {I : List ℕ} (hI : I ∈ subsetsLe N r) :
    liftVecActive q N v (listImg q I) = (active 3 v I : ℚ) := by
  classical
  have hIspec := mem_subsetsLe_iff.mp hI
  have hsub : listImg q I ⊆ (Finset.range N).image (embZMod q) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hIspec.2.2 x (List.mem_toFinset.mp hxF)), rfl⟩
  unfold liftVecActive active
  by_cases h3 : hasKAP 3 I = true
  · have h3ap : has3AP (listImg q I) := (hasKAP_three_iff_has3AP hq hIspec.2.2).mp h3
    simp [h3, h3ap]
  · have hn3ap : ¬ has3AP (listImg q I) := fun h => h3 ((hasKAP_three_iff_has3AP hq hIspec.2.2).mpr h)
    have h3f : hasKAP 3 I = false := Bool.eq_false_iff.mpr h3
    simp [hsub, hn3ap, h3f, finsetToSortedList_listImg hq hI]

lemma quadLasserre_unmasked_eq {q r N : ℕ} [Fact q.Prime] (hq : 2 * N + 3 ≤ q)
    (v : List ℕ → ℤ) :
    let V := (Finset.range N).image (embZMod q)
    let idxV := V.powerset.filter (fun I => I.card ≤ r)
    let aQ := liftVecActive q N v
    (quadLasserre r N (muUnmasked q r N) (active 3 v) : ℚ) =
      (commonDenom q r : ℚ) *
        ∑ I ∈ idxV, ∑ J ∈ idxV, aQ I * aQ J * rawMoment (q := q) (n := 1) r (I ∪ J) := by
  intro V idxV aQ
  unfold quadLasserre
  rw [sumList_eq_finset_sum (subsetsLe_nodup N r)]
  have hinner : ∀ I ∈ (subsetsLe N r).toFinset,
      sumList (subsetsLe N r) (fun J => active 3 v I * active 3 v J * muUnmasked q r N (unionSorted I J)) =
      ∑ J ∈ (subsetsLe N r).toFinset, active 3 v I * active 3 v J * muUnmasked q r N (unionSorted I J) :=
    fun I _ => sumList_eq_finset_sum (subsetsLe_nodup N r) _
  rw [Finset.sum_congr rfl hinner]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => listImg q I) ?_ ?_ ?_ ?_
  · intro I hI
    have hIm := List.mem_toFinset.mp hI
    have hIspec := mem_subsetsLe_iff.mp hIm
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hIspec.2.2 x (List.mem_toFinset.mp hxF)), rfl⟩
    · exact (Finset.card_image_le.trans (List.toFinset_card_le I)).trans hIspec.1
  · intro I1 hI1 I2 hI2 heq
    have h1 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hI1)
    have h2 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hI2)
    rw [← h1, ← h2, heq]
  · intro S hS
    exact ⟨finsetToSortedList q N S, List.mem_toFinset.mpr (finsetToSortedList_mem_subsetsLe hq hS),
      listImg_finsetToSortedList (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)⟩
  · intro I hI
    have hIm := List.mem_toFinset.mp hI
    have hIspec := mem_subsetsLe_iff.mp hIm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun J _ => listImg q J) ?_ ?_ ?_ ?_
    · intro J hJ
      have hJm := List.mem_toFinset.mp hJ
      have hJspec := mem_subsetsLe_iff.mp hJm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hJspec.2.2 x (List.mem_toFinset.mp hxF)), rfl⟩
      · exact (Finset.card_image_le.trans (List.toFinset_card_le J)).trans hJspec.1
    · intro J1 hJ1 J2 hJ2 heq
      have h1 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hJ1)
      have h2 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hJ2)
      rw [← h1, ← h2, heq]
    · intro T hT
      exact ⟨finsetToSortedList q N T, List.mem_toFinset.mpr (finsetToSortedList_mem_subsetsLe hq hT),
        listImg_finsetToSortedList (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)⟩
    · intro J hJ
      have hJm := List.mem_toFinset.mp hJ
      have hJspec := mem_subsetsLe_iff.mp hJm
      have hunion_lt : ∀ x ∈ unionSorted I J, x < N := by
        intro x hx
        rcases (mem_unionSorted_iff I J x).mp hx with hxI | hxJ
        · exact hIspec.2.2 x hxI
        · exact hJspec.2.2 x hxJ
      have hunion_len : (unionSorted I J).length ≤ 2 * r := by
        have h := unionSorted_length_add_interSorted_length I J
        omega
      rw [muUnmasked_cast_rat hunion_lt hunion_len, listImg_unionSorted,
          show aQ (listImg q I) = (active 3 v I : ℚ) from liftVecActive_listImg hq v hIm,
          show aQ (listImg q J) = (active 3 v J : ℚ) from liftVecActive_listImg hq v hJm]
      ring

lemma quadLasserre_masked_eq {q r N : ℕ} [Fact q.Prime] (hq : 2 * N + 3 ≤ q)
    (v : List ℕ → ℤ) :
    let V := (Finset.range N).image (embZMod q)
    let idxV := V.powerset.filter (fun I => I.card ≤ r)
    let aQ := liftVecActive q N v
    (quadLasserre r N (muMasked q r N) v : ℚ) =
      (commonDenom q r : ℚ) *
        ∑ I ∈ idxV, ∑ J ∈ idxV, aQ I * aQ J * maskedMoment (q := q) (n := 1) r (I ∪ J) := by
  intro V idxV aQ
  rw [quad_active r 3 N (muMasked q r N) v (muMasked_zero_of_hasKAP (le_refl 3))]
  unfold quadLasserre
  rw [sumList_eq_finset_sum (subsetsLe_nodup N r)]
  have hinner : ∀ I ∈ (subsetsLe N r).toFinset,
      sumList (subsetsLe N r) (fun J => active 3 v I * active 3 v J * muMasked q r N (unionSorted I J)) =
      ∑ J ∈ (subsetsLe N r).toFinset, active 3 v I * active 3 v J * muMasked q r N (unionSorted I J) :=
    fun I _ => sumList_eq_finset_sum (subsetsLe_nodup N r) _
  rw [Finset.sum_congr rfl hinner]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => listImg q I) ?_ ?_ ?_ ?_
  · intro I hI
    have hIm := List.mem_toFinset.mp hI
    have hIspec := mem_subsetsLe_iff.mp hIm
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hIspec.2.2 x (List.mem_toFinset.mp hxF)), rfl⟩
    · exact (Finset.card_image_le.trans (List.toFinset_card_le I)).trans hIspec.1
  · intro I1 hI1 I2 hI2 heq
    have h1 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hI1)
    have h2 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hI2)
    rw [← h1, ← h2, heq]
  · intro S hS
    exact ⟨finsetToSortedList q N S, List.mem_toFinset.mpr (finsetToSortedList_mem_subsetsLe hq hS),
      listImg_finsetToSortedList (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)⟩
  · intro I hI
    have hIm := List.mem_toFinset.mp hI
    have hIspec := mem_subsetsLe_iff.mp hIm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun J _ => listImg q J) ?_ ?_ ?_ ?_
    · intro J hJ
      have hJm := List.mem_toFinset.mp hJ
      have hJspec := mem_subsetsLe_iff.mp hJm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hJspec.2.2 x (List.mem_toFinset.mp hxF)), rfl⟩
      · exact (Finset.card_image_le.trans (List.toFinset_card_le J)).trans hJspec.1
    · intro J1 hJ1 J2 hJ2 heq
      have h1 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hJ1)
      have h2 := finsetToSortedList_listImg hq (List.mem_toFinset.mp hJ2)
      rw [← h1, ← h2, heq]
    · intro T hT
      exact ⟨finsetToSortedList q N T, List.mem_toFinset.mpr (finsetToSortedList_mem_subsetsLe hq hT),
        listImg_finsetToSortedList (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)⟩
    · intro J hJ
      have hJm := List.mem_toFinset.mp hJ
      have hJspec := mem_subsetsLe_iff.mp hJm
      have hunion_lt : ∀ x ∈ unionSorted I J, x < N := by
        intro x hx
        rcases (mem_unionSorted_iff I J x).mp hx with hxI | hxJ
        · exact hIspec.2.2 x hxI
        · exact hJspec.2.2 x hxJ
      have hunion_len : (unionSorted I J).length ≤ 2 * r := by
        have h := unionSorted_length_add_interSorted_length I J
        omega
      rw [muMasked_cast_rat hq hunion_lt hunion_len, listImg_unionSorted,
          show aQ (listImg q I) = (active 3 v I : ℚ) from liftVecActive_listImg hq v hIm,
          show aQ (listImg q J) = (active 3 v J : ℚ) from liftVecActive_listImg hq v hJm]
      ring

end IntegerMoments

end LasserreMaskInstantiation
