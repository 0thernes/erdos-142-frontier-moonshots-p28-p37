module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset

/-!
# Basic Combinatorial and Logarithmic Bridges for 3-AP-Free Subsets (`MORQ71Mathlib.Basic`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Defines `indep3Finset n` (all 3-AP-free subsets of `{0, ..., n - 1}`) and `I3 n := (indep3Finset n).card`
directly on Mathlib's verbatim `ThreeAPFree` and `rothNumberNat`, and proves:
- hereditary lower bounds `2 ^ rothNumberNat n ≤ I3 n` and `rothNumberNat n ≤ log₂ (I3 n)`,
- inclusion–exclusion multi-extremizer lower bounds `2^(r+1) - 2^t ≤ I3 n` and `3 * 2^(r-1) ≤ I3 n`,
- direct shift-based subadditivity `rothNumberNat (a + b) ≤ rothNumberNat a + rothNumberNat b` and
  multiplicative subadditivity `rothNumberNat (q * m) ≤ q * rothNumberNat m`,
- exact integer, real, and `logb 2` container-cover upper ceilings.
-/

@[expose] public section

namespace MORQ71

open Finset

/-- The finite family of all 3-AP-free subsets of `{0, ..., n - 1}`, built directly on Mathlib's
verbatim `ThreeAPFree` predicate and its computable `Decidable` instance. -/
def indep3Finset (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter (fun A => ThreeAPFree (A : Set ℕ))

/-- `I3 n` is the total number of 3-AP-free subsets of `{0, ..., n - 1}` (OEIS A051013). -/
def I3 (n : ℕ) : ℕ :=
  (indep3Finset n).card

theorem mem_indep3Finset {n : ℕ} {A : Finset ℕ} :
    A ∈ indep3Finset n ↔ A ⊆ Finset.range n ∧ ThreeAPFree (A : Set ℕ) := by
  simp [indep3Finset]

theorem empty_mem_indep3Finset (n : ℕ) : (∅ : Finset ℕ) ∈ indep3Finset n := by
  rw [mem_indep3Finset]
  exact ⟨Finset.empty_subset _, by simp⟩

theorem I3_pos (n : ℕ) : 0 < I3 n :=
  Finset.card_pos.2 ⟨∅, empty_mem_indep3Finset n⟩

theorem I3_pos_real (n : ℕ) : (0 : ℝ) < (I3 n : ℝ) :=
  Nat.cast_pos.2 (I3_pos n)

theorem indep3Finset_mono {m n : ℕ} (h : m ≤ n) : indep3Finset m ⊆ indep3Finset n := by
  intro A hA
  rw [mem_indep3Finset] at hA ⊢
  exact ⟨hA.1.trans (Finset.range_mono h), hA.2⟩

theorem I3_mono : Monotone I3 :=
  fun _ _ h => Finset.card_le_card (indep3Finset_mono h)

theorem rothNumberNat_one : rothNumberNat 1 = 1 := by
  rw [rothNumberNat_def, Finset.range_one, addRothNumber_singleton]

theorem rothNumberNat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rothNumberNat n := by
  have h1 : 1 ≤ rothNumberNat n := by
    calc
      1 = rothNumberNat 1 := rothNumberNat_one.symm
      _ ≤ rothNumberNat n := rothNumberNat.mono hn
  omega

theorem rothNumberNat_pos_real {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (rothNumberNat n : ℝ) :=
  Nat.cast_pos.2 (rothNumberNat_pos hn)

theorem powerset_subset_indep3Finset {n : ℕ} {A : Finset ℕ} (hA : A ∈ indep3Finset n) :
    A.powerset ⊆ indep3Finset n := by
  rw [mem_indep3Finset] at hA
  intro B hB
  rw [Finset.mem_powerset] at hB
  rw [mem_indep3Finset]
  exact ⟨hB.trans hA.1, hA.2.mono (Finset.coe_subset.2 hB)⟩

/-- Unconditional hereditary lower bound: every subset of a maximum 3-AP-free set is 3-AP-free. -/
theorem hereditary_I3_lower (n : ℕ) : 2 ^ rothNumberNat n ≤ I3 n := by
  obtain ⟨A, hAsub, hAcard, hAfree⟩ := rothNumberNat_spec n
  have hAmem : A ∈ indep3Finset n := mem_indep3Finset.2 ⟨hAsub, hAfree⟩
  calc
    2 ^ rothNumberNat n = 2 ^ A.card := by rw [hAcard]
    _ = A.powerset.card := (Finset.card_powerset A).symm
    _ ≤ (indep3Finset n).card := Finset.card_le_card (powerset_subset_indep3Finset hAmem)
    _ = I3 n := rfl

/-- Logarithmic hereditary lower bound: `r_3(n) ≤ log_2(I_3(n))` for every `n : ℕ`. -/
theorem rothNumberNat_le_logb_I3 (n : ℕ) :
    (rothNumberNat n : ℝ) ≤ Real.logb 2 (I3 n) := by
  have hpow : ((2 : ℝ) ^ (rothNumberNat n)) ≤ (I3 n : ℝ) := by
    exact_mod_cast hereditary_I3_lower n
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

/-- Normalized hereditary lower bound: `1 ≤ log_2(I_3(n)) / r_3(n)` for every `n ≥ 1`. -/
theorem one_le_logb_I3_div_rothNumberNat {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.logb 2 (I3 n) / (rothNumberNat n : ℝ) := by
  rw [one_le_div (rothNumberNat_pos_real hn)]
  exact rothNumberNat_le_logb_I3 n

/-- Inclusion–exclusion lower bound for two extremizers `A, B ∈ indep3Finset n` of size
`r = rothNumberNat n` with overlap `t = (A ∩ B).card`. -/
theorem two_extremizers_I3_lower {n : ℕ} {A B : Finset ℕ}
    (hA : A ∈ indep3Finset n) (hB : B ∈ indep3Finset n)
    (hAc : A.card = rothNumberNat n) (hBc : B.card = rothNumberNat n) :
    2 ^ (rothNumberNat n + 1) - 2 ^ (A ∩ B).card ≤ I3 n := by
  have hsub : A.powerset ∪ B.powerset ⊆ indep3Finset n :=
    Finset.union_subset (powerset_subset_indep3Finset hA) (powerset_subset_indep3Finset hB)
  have hcard_le : (A.powerset ∪ B.powerset).card ≤ I3 n := Finset.card_le_card hsub
  have hie : (A.powerset ∪ B.powerset).card + (A.powerset ∩ B.powerset).card =
      A.powerset.card + B.powerset.card := Finset.card_union_add_card_inter _ _
  have hinter : A.powerset ∩ B.powerset = (A ∩ B).powerset := by
    ext s
    simp [Finset.subset_inter_iff]
  rw [hinter, Finset.card_powerset, Finset.card_powerset, Finset.card_powerset,
      hAc, hBc] at hie
  have hpow : 2 ^ rothNumberNat n + 2 ^ rothNumberNat n = 2 ^ (rothNumberNat n + 1) := by
    rw [pow_succ]; ring
  omega

/-- Strict 3/2 separation whenever two extremizers have overlap strictly smaller than `r_3(n) ≥ 1`. -/
theorem two_extremizers_three_halves_I3_lower {n : ℕ} {A B : Finset ℕ}
    (hA : A ∈ indep3Finset n) (hB : B ∈ indep3Finset n)
    (hAc : A.card = rothNumberNat n) (hBc : B.card = rothNumberNat n)
    (hlt : (A ∩ B).card < rothNumberNat n) (hr : 1 ≤ rothNumberNat n) :
    3 * 2 ^ (rothNumberNat n - 1) ≤ I3 n := by
  have h1 := two_extremizers_I3_lower hA hB hAc hBc
  have hle : (A ∩ B).card ≤ rothNumberNat n - 1 := by omega
  have hpow_le : 2 ^ (A ∩ B).card ≤ 2 ^ (rothNumberNat n - 1) :=
    Nat.pow_le_pow_right (by norm_num) hle
  have hr_eq : rothNumberNat n + 1 = (rothNumberNat n - 1) + 2 := by omega
  have h4 : 2 ^ (rothNumberNat n + 1) = 4 * 2 ^ (rothNumberNat n - 1) := by
    rw [hr_eq, pow_add]; ring
  omega

/-- Distinct extremizers automatically have overlap strictly smaller than `r_3(n)`, yielding
both the exact inclusion–exclusion excess and the `3 * 2^(r - 1)` floor. -/
theorem two_distinct_extremizers_I3_lower {n : ℕ} {A B : Finset ℕ}
    (hA : A ∈ indep3Finset n) (hB : B ∈ indep3Finset n)
    (hAc : A.card = rothNumberNat n) (hBc : B.card = rothNumberNat n)
    (hne : A ≠ B) (hr : 1 ≤ rothNumberNat n) :
    3 * 2 ^ (rothNumberNat n - 1) ≤ I3 n := by
  have hlt : (A ∩ B).card < rothNumberNat n := by
    by_contra hge
    have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have heqA : (A ∩ B).card = A.card := by omega
    have hAB : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub : A ⊆ B := by
      rw [← hAB]
      exact Finset.inter_subset_right
    have heq : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hne heq
  exact two_extremizers_three_halves_I3_lower hA hB hAc hBc hlt hr

/-- Shifting down a 3-AP-free set of naturals all `≥ a` by `a` preserves `ThreeAPFree`. -/
private theorem threeAPFree_image_sub {S : Finset ℕ} {a : ℕ}
    (hS : ThreeAPFree (S : Set ℕ)) (hge : ∀ x ∈ S, a ≤ x) :
    ThreeAPFree ((S.image (· - a) : Finset ℕ) : Set ℕ) := by
  intro x hx y hy z hz hxyz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := hz
  have hu' : a ≤ u := hge u hu
  have hv' : a ≤ v := hge v hv
  have hw' : a ≤ w := hge w hw
  have huvw : u + w = v + v := by omega
  have huv : u = v := hS hu hv hw huvw
  rw [huv]

/-- Direct shift-based proof of subadditivity of Mathlib's `rothNumberNat`:
split an extremal 3-AP-free subset `A ⊆ range (a + b)` into `A ∩ range a` and
`A ∩ Ico a (a + b)`, then shift the upper block down by `a` into `range b`. -/
theorem rothNumberNat_subadditive (a b : ℕ) :
    rothNumberNat (a + b) ≤ rothNumberNat a + rothNumberNat b := by
  obtain ⟨A, hAsub, hAcard, hAfree⟩ := rothNumberNat_spec (a + b)
  let A₁ : Finset ℕ := A ∩ Finset.range a
  let A₂ : Finset ℕ := A ∩ Finset.Ico a (a + b)
  have hcover : A ⊆ A₁ ∪ A₂ := by
    intro x hx
    have hxlt : x < a + b := Finset.mem_range.1 (hAsub hx)
    by_cases hxa : x < a
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, Finset.mem_range.2 hxa⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.2 ⟨hx, Finset.mem_Ico.2 ⟨Nat.le_of_not_lt hxa, hxlt⟩⟩)
  have hA1_le : A₁.card ≤ rothNumberNat a :=
    (hAfree.mono (Finset.coe_subset.2 Finset.inter_subset_left)).le_addRothNumber
      Finset.inter_subset_right
  have hA2_ge : ∀ x ∈ A₂, a ≤ x := fun x hx => (Finset.mem_Ico.1 (Finset.mem_inter.1 hx).2).1
  have hA2_inj : Set.InjOn (· - a) (A₂ : Set ℕ) := by
    intro x hx y hy hxy
    dsimp at hxy
    have hx' : a ≤ x := hA2_ge x hx
    have hy' : a ≤ y := hA2_ge y hy
    omega
  have hA2_shift_sub : A₂.image (· - a) ⊆ Finset.range b := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    have hxIco := Finset.mem_Ico.1 (Finset.mem_inter.1 hx).2
    exact Finset.mem_range.2 (by omega)
  have hA2_shift_free : ThreeAPFree ((A₂.image (· - a) : Finset ℕ) : Set ℕ) :=
    threeAPFree_image_sub (hAfree.mono (Finset.coe_subset.2 Finset.inter_subset_left)) hA2_ge
  have hA2_le : A₂.card ≤ rothNumberNat b := by
    rw [← Finset.card_image_of_injOn hA2_inj]
    exact hA2_shift_free.le_addRothNumber hA2_shift_sub
  calc
    rothNumberNat (a + b) = A.card := hAcard.symm
    _ ≤ (A₁ ∪ A₂).card := Finset.card_le_card hcover
    _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
    _ ≤ rothNumberNat a + rothNumberNat b := Nat.add_le_add hA1_le hA2_le

/-- Multiplicative subadditivity: `r_3(q * m) ≤ q * r_3(m)` for all `q, m : ℕ`. -/
theorem rothNumberNat_mul_le (q m : ℕ) :
    rothNumberNat (q * m) ≤ q * rothNumberNat m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    calc
      rothNumberNat (q * m + m) ≤ rothNumberNat (q * m) + rothNumberNat m :=
        rothNumberNat_subadditive (q * m) m
      _ ≤ q * rothNumberNat m + rothNumberNat m := Nat.add_le_add_right ih _

/-- Dyadic subadditivity of `rothNumberNat`: `r_3(2^(j+1)) ≤ 2 * r_3(2^j)`. -/
theorem rothNumberNat_dyadic_subadditive (j : ℕ) :
    rothNumberNat (2 ^ (j + 1)) ≤ 2 * rothNumberNat (2 ^ j) := by
  rw [pow_succ']
  exact rothNumberNat_mul_le 2 (2 ^ j)

/-- Exact integer container-cover ceiling: any finite family `C` covering all 3-AP-free subsets of
`{0, ..., n - 1}` with container sizes `≤ R` bounds `I3 n ≤ C.card * 2 ^ R`. -/
theorem container_cover_I3_upper {n R : ℕ} {C : Finset (Finset ℕ)}
    (hcov : ∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c)
    (hcard : ∀ c ∈ C, c.card ≤ R) :
    I3 n ≤ C.card * 2 ^ R := by
  have hsub : indep3Finset n ⊆ C.biUnion Finset.powerset := by
    intro A hA
    obtain ⟨c, hcC, hAc⟩ := hcov A hA
    exact Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_powerset.2 hAc⟩
  calc
    I3 n = (indep3Finset n).card := rfl
    _ ≤ (C.biUnion Finset.powerset).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, c.powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 2 ^ R := by
      refine Finset.sum_le_sum fun c hc => ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (hcard c hc)
    _ = C.card * 2 ^ R := by simp

/-- Real-exponent container-cover ceiling avoiding integer floor/ceiling rounding friction. -/
theorem container_cover_I3_upper_real {n : ℕ} {R : ℝ} {C : Finset (Finset ℕ)}
    (hcov : ∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c)
    (hcard : ∀ c ∈ C, (c.card : ℝ) ≤ R) :
    (I3 n : ℝ) ≤ (C.card : ℝ) * (2 : ℝ) ^ R := by
  have hsub : indep3Finset n ⊆ C.biUnion Finset.powerset := by
    intro A hA
    obtain ⟨c, hcC, hAc⟩ := hcov A hA
    exact Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_powerset.2 hAc⟩
  have hnat : I3 n ≤ ∑ c ∈ C, 2 ^ c.card := by
    calc
      I3 n = (indep3Finset n).card := rfl
      _ ≤ (C.biUnion Finset.powerset).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, c.powerset.card := Finset.card_biUnion_le
      _ = ∑ c ∈ C, 2 ^ c.card := by simp [Finset.card_powerset]
  have hreal : (I3 n : ℝ) ≤ ∑ c ∈ C, ((2 : ℝ) ^ (c.card : ℝ)) := by
    have h1 : (I3 n : ℝ) ≤ ((∑ c ∈ C, 2 ^ c.card : ℕ) : ℝ) := by exact_mod_cast hnat
    refine h1.trans_eq ?_
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.rpow_natCast]
  calc
    (I3 n : ℝ) ≤ ∑ c ∈ C, ((2 : ℝ) ^ (c.card : ℝ)) := hreal
    _ ≤ ∑ _c ∈ C, (2 : ℝ) ^ R := by
      refine Finset.sum_le_sum fun c hc => ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hcard c hc)
    _ = (C.card : ℝ) * (2 : ℝ) ^ R := by simp

/-- Logarithmic container-cover ceiling: `log_2(I_3(n)) ≤ log_2(|C|) + R`. -/
theorem container_cover_logb_I3_upper {n : ℕ} {R : ℝ} {C : Finset (Finset ℕ)}
    (hcov : ∀ A ∈ indep3Finset n, ∃ c ∈ C, A ⊆ c)
    (hcard : ∀ c ∈ C, (c.card : ℝ) ≤ R) :
    Real.logb 2 (I3 n) ≤ Real.logb 2 (C.card : ℝ) + R := by
  obtain ⟨c₀, hc₀, _⟩ := hcov ∅ (empty_mem_indep3Finset n)
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨c₀, hc₀⟩)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  have hle := container_cover_I3_upper_real hcov hcard
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (I3_pos_real n) hle
  rw [Real.logb_mul hCpos.ne' h2pos.ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  exact hlog

end MORQ71
