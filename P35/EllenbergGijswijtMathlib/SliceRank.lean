import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Slice Rank of 3-Tensors and Tao's Diagonal Slice-Rank Lemma

This file defines 3-tensor slices, slice decompositions, and `sliceRank` over an arbitrary
field `K`, and proves:

* `hasSliceRankLe_iff_exists_hasSliceDecomp`: equivalence between arbitrary `r`-slice sums and
  explicit 3-mode `(r₁, r₂, r₃)` decompositions with `r₁ + r₂ + r₃ = r`.
* `sliceRank_add_le`: subadditivity of slice rank under tensor addition.
* `sliceRank_perturb_bounds`: exact stability of slice rank under low-rank perturbations.
* `sliceRank_restrict_le` and `sliceRank_comp_le`: monotonicity of slice rank under
  multilinear (Strassen) tensor restriction and coordinate pullbacks.
* `sliceRank_diag_eq_card`: Tao's Diagonal Slice-Rank Lemma — for any finite set `A : Finset α`
  and nonzero scalar weights `c : α → K` on `A`, the diagonal tensor `diagTensor A c` has
  slice rank equal to `A.card`.
-/

namespace EllenbergGijswijt

open scoped BigOperators
open Finset

section Definitions

variable {K : Type*} [Field K] {α β γ : Type*}

/-- A 3-tensor `S : α → β → γ → K` is a mode-1 slice if it factors as `f x * g y z`. -/
def IsSlice1 (S : α → β → γ → K) : Prop :=
  ∃ (f : α → K) (g : β → γ → K), ∀ x y z, S x y z = f x * g y z

/-- A 3-tensor `S : α → β → γ → K` is a mode-2 slice if it factors as `f y * g x z`. -/
def IsSlice2 (S : α → β → γ → K) : Prop :=
  ∃ (f : β → K) (g : α → γ → K), ∀ x y z, S x y z = f y * g x z

/-- A 3-tensor `S : α → β → γ → K` is a mode-3 slice if it factors as `f z * g x y`. -/
def IsSlice3 (S : α → β → γ → K) : Prop :=
  ∃ (f : γ → K) (g : α → β → K), ∀ x y z, S x y z = f z * g x y

/-- A 3-tensor is a slice if it is a mode-1, mode-2, or mode-3 slice. -/
def IsSlice (S : α → β → γ → K) : Prop :=
  IsSlice1 S ∨ IsSlice2 S ∨ IsSlice3 S

/-- `T` has slice rank at most `r` if it is a sum of `r` slices. -/
def HasSliceRankLe (T : α → β → γ → K) (r : ℕ) : Prop :=
  ∃ S : Fin r → α → β → γ → K, (∀ i, IsSlice (S i)) ∧ ∀ x y z, T x y z = ∑ i : Fin r, S i x y z

/-- Explicit 3-mode slice decomposition with `r₁` mode-1, `r₂` mode-2, and `r₃` mode-3 slices. -/
def HasSliceDecomp (T : α → β → γ → K) (r₁ r₂ r₃ : ℕ) : Prop :=
  ∃ (f₁ : Fin r₁ → α → K) (g₁ : Fin r₁ → β → γ → K)
    (f₂ : Fin r₂ → β → K) (g₂ : Fin r₂ → α → γ → K)
    (f₃ : Fin r₃ → γ → K) (g₃ : Fin r₃ → α → β → K),
    ∀ x y z, T x y z =
      (∑ i : Fin r₁, f₁ i x * g₁ i y z) +
      (∑ j : Fin r₂, f₂ j y * g₂ j x z) +
      (∑ k : Fin r₃, f₃ k z * g₃ k x y)

/-- The slice rank of a 3-tensor `T : α → β → γ → K`, defined as the least `r : ℕ`
such that `T` is a sum of `r` slices. -/
noncomputable def sliceRank (T : α → β → γ → K) : ℕ :=
  sInf {r : ℕ | HasSliceRankLe T r}

/-- A 3-tensor has finite slice rank if it admits some finite slice decomposition. -/
def HasFiniteSliceRank (T : α → β → γ → K) : Prop :=
  ∃ r : ℕ, HasSliceRankLe T r

end Definitions

section BasicProperties

variable {K : Type*} [Field K] {α β γ : Type*}

lemma isSlice1_smul {S : α → β → γ → K} (c : K) (h : IsSlice1 S) :
    IsSlice1 (fun x y z => c * S x y z) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun x => c * f x, g, fun x y z => by dsimp only; rw [hfg, mul_assoc]⟩

lemma isSlice2_smul {S : α → β → γ → K} (c : K) (h : IsSlice2 S) :
    IsSlice2 (fun x y z => c * S x y z) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun y => c * f y, g, fun x y z => by dsimp only; rw [hfg, mul_assoc]⟩

lemma isSlice3_smul {S : α → β → γ → K} (c : K) (h : IsSlice3 S) :
    IsSlice3 (fun x y z => c * S x y z) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun z => c * f z, g, fun x y z => by dsimp only; rw [hfg, mul_assoc]⟩

lemma isSlice_smul {S : α → β → γ → K} (c : K) (h : IsSlice S) :
    IsSlice (fun x y z => c * S x y z) := by
  rcases h with h1 | h2 | h3
  · exact Or.inl (isSlice1_smul c h1)
  · exact Or.inr (Or.inl (isSlice2_smul c h2))
  · exact Or.inr (Or.inr (isSlice3_smul c h3))

lemma isSlice_neg {S : α → β → γ → K} (h : IsSlice S) :
    IsSlice (fun x y z => -S x y z) := by
  have h1 := isSlice_smul (-1 : K) h
  convert h1 using 1
  ext x y z
  ring

lemma hasSliceRankLe_zero : HasSliceRankLe (0 : α → β → γ → K) 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun x y z => ?_⟩
  simp

lemma sliceRank_zero : sliceRank (0 : α → β → γ → K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le hasSliceRankLe_zero

lemma sliceRank_le_of_hasSliceRankLe {T : α → β → γ → K} {r : ℕ} (h : HasSliceRankLe T r) :
    sliceRank T ≤ r :=
  Nat.sInf_le h

lemma hasSliceRankLe_sliceRank {T : α → β → γ → K} (h : HasFiniteSliceRank T) :
    HasSliceRankLe T (sliceRank T) :=
  Nat.sInf_mem h

lemma le_sliceRank_of_forall {T : α → β → γ → K} {m : ℕ} (hfin : HasFiniteSliceRank T)
    (h : ∀ r, HasSliceRankLe T r → m ≤ r) : m ≤ sliceRank T :=
  le_csInf hfin h

lemma hasSliceRankLe_of_hasSliceDecomp {T : α → β → γ → K} {r₁ r₂ r₃ : ℕ}
    (h : HasSliceDecomp T r₁ r₂ r₃) : HasSliceRankLe T (r₁ + r₂ + r₃) := by
  rcases h with ⟨f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  let S₁ : Fin r₁ → α → β → γ → K := fun i x y z => f₁ i x * g₁ i y z
  let S₂ : Fin r₂ → α → β → γ → K := fun j x y z => f₂ j y * g₂ j x z
  let S₃ : Fin r₃ → α → β → γ → K := fun k x y z => f₃ k z * g₃ k x y
  let S₁₂ : Fin (r₁ + r₂) → α → β → γ → K := Fin.addCases S₁ S₂
  let S : Fin (r₁ + r₂ + r₃) → α → β → γ → K := Fin.addCases S₁₂ S₃
  refine ⟨S, ?_, ?_⟩
  · intro idx
    refine Fin.addCases ?_ ?_ idx
    · intro idx12
      simp only [S, Fin.addCases_left]
      refine Fin.addCases ?_ ?_ idx12
      · intro i
        simp only [S₁₂, Fin.addCases_left]
        exact Or.inl ⟨f₁ i, g₁ i, fun _ _ _ => rfl⟩
      · intro j
        simp only [S₁₂, Fin.addCases_right]
        exact Or.inr (Or.inl ⟨f₂ j, g₂ j, fun _ _ _ => rfl⟩)
    · intro k
      simp only [S, Fin.addCases_right]
      exact Or.inr (Or.inr ⟨f₃ k, g₃ k, fun _ _ _ => rfl⟩)
  · intro x y z
    rw [hT x y z]
    simp only [Fin.sum_univ_add, S, S₁₂, Fin.addCases_left, Fin.addCases_right, S₁, S₂, S₃]

lemma sliceRank_le_of_hasSliceDecomp {T : α → β → γ → K} {r₁ r₂ r₃ : ℕ}
    (h : HasSliceDecomp T r₁ r₂ r₃) : sliceRank T ≤ r₁ + r₂ + r₃ :=
  sliceRank_le_of_hasSliceRankLe (hasSliceRankLe_of_hasSliceDecomp h)

lemma exists_hasSliceDecomp_of_hasSliceRankLe {T : α → β → γ → K} {r : ℕ}
    (h : HasSliceRankLe T r) :
    ∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ = r ∧ HasSliceDecomp T r₁ r₂ r₃ := by
  classical
  rcases h with ⟨S, hS, hT⟩
  let I₁ : Finset (Fin r) := Finset.univ.filter (fun i => IsSlice1 (S i))
  let I₂ : Finset (Fin r) := Finset.univ.filter (fun i => ¬ IsSlice1 (S i) ∧ IsSlice2 (S i))
  let I₃ : Finset (Fin r) := Finset.univ.filter (fun i => ¬ IsSlice1 (S i) ∧ ¬ IsSlice2 (S i))
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hi2.1 hi1
  have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := by
    rw [Finset.disjoint_left]
    intro i hi12 hi3
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi12 hi3
    rcases hi12 with h1 | ⟨_, h2⟩
    · exact hi3.1 h1
    · exact hi3.2 h2
  have hunion : (I₁ ∪ I₂) ∪ I₃ = Finset.univ := by
    ext i
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : IsSlice1 (S i)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : IsSlice2 (S i)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  have hcard : I₁.card + I₂.card + I₃.card = r := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  let e₁ : Fin I₁.card ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
  let e₂ : Fin I₂.card ≃ I₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₂)).symm
  let e₃ : Fin I₃.card ≃ I₃ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₃)).symm
  have hI₁ : ∀ i : Fin I₁.card, IsSlice1 (S (e₁ i).1) := fun i => by
    have hi := (e₁ i).2
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  have hI₂ : ∀ j : Fin I₂.card, IsSlice2 (S (e₂ j).1) := fun j => by
    have hj := (e₂ j).2
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj.2
  have hI₃ : ∀ k : Fin I₃.card, IsSlice3 (S (e₃ k).1) := fun k => by
    have hk := (e₃ k).2
    simp only [I₃, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hS (e₃ k).1 with h1 | h2 | h3
    · exact (hk.1 h1).elim
    · exact (hk.2 h2).elim
    · exact h3
  choose f₁ g₁ hf₁ using hI₁
  choose f₂ g₂ hf₂ using hI₂
  choose f₃ g₃ hf₃ using hI₃
  refine ⟨I₁.card, I₂.card, I₃.card, hcard, f₁, g₁, f₂, g₂, f₃, g₃, ?_⟩
  intro x y z
  rw [hT x y z, ← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hs1 : ∑ i ∈ I₁, S i x y z = ∑ i : Fin I₁.card, f₁ i x * g₁ i y z := by
    rw [← Finset.sum_coe_sort I₁]
    rw [← Equiv.sum_comp e₁]
    exact Finset.sum_congr rfl fun i _ => hf₁ i x y z
  have hs2 : ∑ j ∈ I₂, S j x y z = ∑ j : Fin I₂.card, f₂ j y * g₂ j x z := by
    rw [← Finset.sum_coe_sort I₂]
    rw [← Equiv.sum_comp e₂]
    exact Finset.sum_congr rfl fun j _ => hf₂ j x y z
  have hs3 : ∑ k ∈ I₃, S k x y z = ∑ k : Fin I₃.card, f₃ k z * g₃ k x y := by
    rw [← Finset.sum_coe_sort I₃]
    rw [← Equiv.sum_comp e₃]
    exact Finset.sum_congr rfl fun k _ => hf₃ k x y z
  rw [hs1, hs2, hs3]

theorem hasSliceRankLe_iff_exists_hasSliceDecomp {T : α → β → γ → K} {r : ℕ} :
    HasSliceRankLe T r ↔ ∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ = r ∧ HasSliceDecomp T r₁ r₂ r₃ := by
  constructor
  · exact exists_hasSliceDecomp_of_hasSliceRankLe
  · rintro ⟨r₁, r₂, r₃, rfl, h⟩
    exact hasSliceRankLe_of_hasSliceDecomp h

/-- Every tensor with finite first coordinate space has finite slice rank `≤ Fintype.card α`. -/
lemma hasSliceRankLe_fintype_left [Fintype α] (T : α → β → γ → K) :
    HasSliceRankLe T (Fintype.card α) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨fun i x y z => (if x = e i then (1 : K) else 0) * T (e i) y z, ?_, ?_⟩
  · intro i
    exact Or.inl ⟨fun x => if x = e i then (1 : K) else 0, fun y z => T (e i) y z, fun _ _ _ => rfl⟩
  · intro x y z
    rw [Equiv.sum_comp e (fun a => (if x = a then (1 : K) else 0) * T a y z)]
    simp

lemma hasFiniteSliceRank_of_fintype_left [Fintype α] (T : α → β → γ → K) :
    HasFiniteSliceRank T :=
  ⟨Fintype.card α, hasSliceRankLe_fintype_left T⟩

lemma sliceRank_le_card_left [Fintype α] (T : α → β → γ → K) :
    sliceRank T ≤ Fintype.card α :=
  sliceRank_le_of_hasSliceRankLe (hasSliceRankLe_fintype_left T)

/-- Subadditivity of `HasSliceRankLe`. -/
lemma hasSliceRankLe_add {T₁ T₂ : α → β → γ → K} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe T₁ r₁) (h₂ : HasSliceRankLe T₂ r₂) :
    HasSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨S₁, hS₁, hT₁⟩
  rcases h₂ with ⟨S₂, hS₂, hT₂⟩
  refine ⟨Fin.addCases S₁ S₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i₁; simp only [Fin.addCases_left]; exact hS₁ i₁
    · intro i₂; simp only [Fin.addCases_right]; exact hS₂ i₂
  · intro x y z
    change T₁ x y z + T₂ x y z = _
    rw [hT₁ x y z, hT₂ x y z, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- Exact slice-rank subadditivity: `sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂`. -/
theorem sliceRank_add_le {T₁ T₂ : α → β → γ → K}
    (h₁ : HasFiniteSliceRank T₁) (h₂ : HasFiniteSliceRank T₂) :
    sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂ :=
  sliceRank_le_of_hasSliceRankLe
    (hasSliceRankLe_add (hasSliceRankLe_sliceRank h₁) (hasSliceRankLe_sliceRank h₂))

lemma hasSliceRankLe_neg {T : α → β → γ → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (-T) r := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun i x y z => -S i x y z, fun i => isSlice_neg (hS i), fun x y z => ?_⟩
  change -(T x y z) = _
  rw [hT x y z, Finset.sum_neg_distrib]

lemma hasFiniteSliceRank_neg {T : α → β → γ → K} (h : HasFiniteSliceRank T) :
    HasFiniteSliceRank (-T) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, hasSliceRankLe_neg hr⟩

theorem sliceRank_neg (T : α → β → γ → K) : sliceRank (-T) = sliceRank T := by
  unfold sliceRank
  congr 1
  ext r
  constructor
  · intro hr
    have := hasSliceRankLe_neg hr
    rwa [neg_neg] at this
  · exact hasSliceRankLe_neg

lemma hasSliceRankLe_smul {T : α → β → γ → K} {r : ℕ} (c : K) (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun x y z => c * T x y z) r := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun i x y z => c * S i x y z, fun i => isSlice_smul c (hS i), fun x y z => ?_⟩
  dsimp only
  rw [hT x y z, Finset.mul_sum]

theorem sliceRank_smul_le {T : α → β → γ → K} (c : K) (h : HasFiniteSliceRank T) :
    sliceRank (fun x y z => c * T x y z) ≤ sliceRank T :=
  sliceRank_le_of_hasSliceRankLe (hasSliceRankLe_smul c (hasSliceRankLe_sliceRank h))

/-- Exact lower stability of slice rank under an additive perturbation `E`. -/
theorem sliceRank_le_add_perturb {T E : α → β → γ → K}
    (hTE : HasFiniteSliceRank (T + E)) (hE : HasFiniteSliceRank E) :
    sliceRank T ≤ sliceRank (T + E) + sliceRank E := by
  have hEq : T = (T + E) + (-E) := by ext x y z; simp
  calc sliceRank T
      = sliceRank ((T + E) + (-E)) := by rw [← hEq]
    _ ≤ sliceRank (T + E) + sliceRank (-E) :=
        sliceRank_add_le hTE (hasFiniteSliceRank_neg hE)
    _ = sliceRank (T + E) + sliceRank E := by rw [sliceRank_neg]

/-- Two-sided exact slice-rank stability under low-rank perturbations:
`|sliceRank (T + E) - sliceRank T| ≤ sliceRank E`. -/
theorem sliceRank_perturb_bounds {T E : α → β → γ → K}
    (hT : HasFiniteSliceRank T) (hE : HasFiniteSliceRank E) :
    sliceRank (T + E) ≤ sliceRank T + sliceRank E ∧
    sliceRank T ≤ sliceRank (T + E) + sliceRank E := by
  have hTE : HasFiniteSliceRank (T + E) := by
    rcases hT with ⟨r₁, hr₁⟩
    rcases hE with ⟨r₂, hr₂⟩
    exact ⟨r₁ + r₂, hasSliceRankLe_add hr₁ hr₂⟩
  exact ⟨sliceRank_add_le hT hE, sliceRank_le_add_perturb hTE hE⟩

/-- Multilinear (Strassen) restriction of a 3-tensor `T : α → β → γ → K` along linear maps
represented by matrices `A : α' → α → K`, `B : β' → β → K`, `C : γ' → γ → K`. -/
def restrictTensor [Fintype α] [Fintype β] [Fintype γ]
    {α' β' γ' : Type*}
    (A : α' → α → K) (B : β' → β → K) (C : γ' → γ → K)
    (T : α → β → γ → K) : α' → β' → γ' → K :=
  fun x' y' z' => ∑ x : α, ∑ y : β, ∑ z : γ, A x' x * B y' y * C z' z * T x y z

lemma isSlice_restrictTensor [Fintype α] [Fintype β] [Fintype γ]
    {α' β' γ' : Type*}
    (A : α' → α → K) (B : β' → β → K) (C : γ' → γ → K)
    {S : α → β → γ → K} (hS : IsSlice S) :
    IsSlice (restrictTensor A B C S) := by
  rcases hS with ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩
  · left
    refine ⟨fun x' => ∑ x : α, A x' x * f x,
            fun y' z' => ∑ y : β, ∑ z : γ, B y' y * C z' z * g y z, ?_⟩
    intro x' y' z'
    unfold restrictTensor
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hfg x y z]; ring
  · right; left
    refine ⟨fun y' => ∑ y : β, B y' y * f y,
            fun x' z' => ∑ x : α, ∑ z : γ, A x' x * C z' z * g x z, ?_⟩
    intro x' y' z'
    unfold restrictTensor
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hfg x y z]; ring
  · right; right
    refine ⟨fun z' => ∑ z : γ, C z' z * f z,
            fun x' y' => ∑ x : α, ∑ y : β, A x' x * B y' y * g x y, ?_⟩
    intro x' y' z'
    unfold restrictTensor
    calc ∑ x : α, ∑ y : β, ∑ z : γ, A x' x * B y' y * C z' z * S x y z
        = ∑ x : α, ∑ z : γ, ∑ y : β, A x' x * B y' y * C z' z * S x y z := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z : γ, ∑ x : α, ∑ y : β, A x' x * B y' y * C z' z * S x y z := Finset.sum_comm
      _ = (∑ z : γ, C z' z * f z) * ∑ x : α, ∑ y : β, A x' x * B y' y * g x y := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hfg x y z]; ring

lemma hasSliceRankLe_restrictTensor [Fintype α] [Fintype β] [Fintype γ]
    {α' β' γ' : Type*}
    (A : α' → α → K) (B : β' → β → K) (C : γ' → γ → K)
    {T : α → β → γ → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (restrictTensor A B C T) r := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun i => restrictTensor A B C (S i),
          fun i => isSlice_restrictTensor A B C (hS i), ?_⟩
  intro x' y' z'
  unfold restrictTensor
  simp_rw [hT]
  calc ∑ x : α, ∑ y : β, ∑ z : γ, A x' x * B y' y * C z' z * ∑ i : Fin r, S i x y z
      = ∑ x : α, ∑ y : β, ∑ z : γ, ∑ i : Fin r, A x' x * B y' y * C z' z * S i x y z := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => Finset.mul_sum ..
    _ = ∑ x : α, ∑ y : β, ∑ i : Fin r, ∑ z : γ, A x' x * B y' y * C z' z * S i x y z := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x : α, ∑ i : Fin r, ∑ y : β, ∑ z : γ, A x' x * B y' y * C z' z * S i x y z := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i : Fin r, ∑ x : α, ∑ y : β, ∑ z : γ, A x' x * B y' y * C z' z * S i x y z :=
          Finset.sum_comm

/-- Monotonicity of slice rank under multilinear tensor restriction. -/
theorem sliceRank_restrict_le [Fintype α] [Fintype β] [Fintype γ]
    {α' β' γ' : Type*}
    (A : α' → α → K) (B : β' → β → K) (C : γ' → γ → K)
    (T : α → β → γ → K) :
    sliceRank (restrictTensor A B C T) ≤ sliceRank T :=
  sliceRank_le_of_hasSliceRankLe
    (hasSliceRankLe_restrictTensor A B C
      (hasSliceRankLe_sliceRank (hasFiniteSliceRank_of_fintype_left T)))

/-- Coordinate pullback / indicator restriction of a 3-tensor (works without `Fintype`). -/
lemma hasSliceRankLe_comp {α' β' γ' : Type*}
    (u : α' → α) (v : β' → β) (w : γ' → γ)
    {T : α → β → γ → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun x y z => T (u x) (v y) (w z)) r := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun i x y z => S i (u x) (v y) (w z), ?_, fun x y z => hT (u x) (v y) (w z)⟩
  intro i
  rcases hS i with ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩
  · exact Or.inl ⟨fun x => f (u x), fun y z => g (v y) (w z), fun x y z => hfg _ _ _⟩
  · exact Or.inr (Or.inl ⟨fun y => f (v y), fun x z => g (u x) (w z), fun x y z => hfg _ _ _⟩)
  · exact Or.inr (Or.inr ⟨fun z => f (w z), fun x y => g (u x) (v y), fun x y z => hfg _ _ _⟩)

theorem sliceRank_comp_le {α' β' γ' : Type*}
    (u : α' → α) (v : β' → β) (w : γ' → γ)
    {T : α → β → γ → K} (hfin : HasFiniteSliceRank T) :
    sliceRank (fun x y z => T (u x) (v y) (w z)) ≤ sliceRank T :=
  sliceRank_le_of_hasSliceRankLe (hasSliceRankLe_comp u v w (hasSliceRankLe_sliceRank hfin))

/-- Pointwise restriction of a 3-tensor to indicator functions on each coordinate. -/
lemma hasSliceRankLe_mul_indicators
    (p₁ : α → K) (p₂ : β → K) (p₃ : γ → K)
    {T : α → β → γ → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun x y z => p₁ x * p₂ y * p₃ z * T x y z) r := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun i x y z => p₁ x * p₂ y * p₃ z * S i x y z, ?_, ?_⟩
  · intro i
    rcases hS i with ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩
    · exact Or.inl ⟨fun x => p₁ x * f x, fun y z => p₂ y * p₃ z * g y z,
        fun x y z => by dsimp only; rw [hfg]; ring⟩
    · exact Or.inr (Or.inl ⟨fun y => p₂ y * f y, fun x z => p₁ x * p₃ z * g x z,
        fun x y z => by dsimp only; rw [hfg]; ring⟩)
    · exact Or.inr (Or.inr ⟨fun z => p₃ z * f z, fun x y => p₁ x * p₂ y * g x y,
        fun x y z => by dsimp only; rw [hfg]; ring⟩)
  · intro x y z
    dsimp only
    rw [hT x y z, Finset.mul_sum]

theorem sliceRank_mul_indicators_le
    (p₁ : α → K) (p₂ : β → K) (p₃ : γ → K)
    {T : α → β → γ → K} (hfin : HasFiniteSliceRank T) :
    sliceRank (fun x y z => p₁ x * p₂ y * p₃ z * T x y z) ≤ sliceRank T :=
  sliceRank_le_of_hasSliceRankLe
    (hasSliceRankLe_mul_indicators p₁ p₂ p₃ (hasSliceRankLe_sliceRank hfin))

end BasicProperties

section TaoDiagonalLemma

variable {K : Type*} [Field K]

/-- Every subspace `W ≤ (ι → K)` of a finite-dimensional coordinate space contains a vector
whose support has cardinality at least `Module.finrank K W`. Works over arbitrary fields `K`
(including `GF(2)` and `GF(3)`). -/
lemma exists_mem_card_support_ge_finrank [DecidableEq K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (ι → K)) :
    ∃ v ∈ W, Module.finrank K W ≤ (Finset.univ.filter (fun x : ι => v x ≠ 0)).card := by
  have step : ∀ k : ℕ, ∀ v ∈ W,
      Fintype.card ι - (Finset.univ.filter (fun x : ι => v x ≠ 0)).card ≤ k →
      ∃ u ∈ W, Module.finrank K W ≤ (Finset.univ.filter (fun x : ι => u x ≠ 0)).card := by
    intro k
    induction k with
    | zero =>
      intro v hv hk
      have hcard_le : (Finset.univ.filter (fun x : ι => v x ≠ 0)).card ≤ Fintype.card ι := by
        simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset ι) (fun x => v x ≠ 0)
      have hcard_eq : (Finset.univ.filter (fun x : ι => v x ≠ 0)).card = Fintype.card ι := by
        omega
      refine ⟨v, hv, ?_⟩
      calc Module.finrank K W
          ≤ Module.finrank K (ι → K) := Submodule.finrank_le W
        _ = Fintype.card ι := Module.finrank_pi K
        _ = (Finset.univ.filter (fun x : ι => v x ≠ 0)).card := hcard_eq.symm
    | succ k ih =>
      intro v hv hk
      let S : Finset ι := Finset.univ.filter (fun x : ι => v x ≠ 0)
      by_cases hge : Module.finrank K W ≤ S.card
      · exact ⟨v, hv, hge⟩
      · have hlt : S.card < Module.finrank K W := Nat.lt_of_not_ge hge
        let π : W →ₗ[K] (S → K) :=
          { toFun := fun w x => w.1 x.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnotinj : ¬ Function.Injective π := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi K, Fintype.card_coe] at hle
          omega
        rw [injective_iff_map_eq_zero] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨w, hwπ, hwne⟩
        have hw1ne : w.1 ≠ 0 := fun h => hwne (Subtype.ext h)
        have hex : ∃ x₀ : ι, w.1 x₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hw1ne (funext hall)
        rcases hex with ⟨x₀, hx₀⟩
        have hx₀_not_S : x₀ ∉ S := by
          intro hmem
          have := congrFun hwπ ⟨x₀, hmem⟩
          exact hx₀ this
        have hvx₀ : v x₀ = 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx₀_not_S
          exact hx₀_not_S
        let S' : Finset ι := Finset.univ.filter (fun x : ι => (v + w.1) x ≠ 0)
        have hsub : S ⊂ S' := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x₀, ?_, hx₀_not_S⟩
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hvx₀, zero_add]
            exact hx₀
          · intro x hx
            have hwx : w.1 x = 0 := congrFun hwπ ⟨x, hx⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hwx, add_zero]
            exact hx
        have hstrict : S.card < S'.card := Finset.card_lt_card hsub
        have hk' : Fintype.card ι - S.card ≤ k + 1 := hk
        exact ih (v + w.1) (W.add_mem hv w.2) (show Fintype.card ι - S'.card ≤ k by omega)
  exact step (Fintype.card ι) 0 W.zero_mem (Nat.sub_le _ _)

/-- The diagonal 3-tensor supported on a finite set `A : Finset α` with diagonal entries `c : α → K`. -/
def diagTensor {α : Type*} [DecidableEq α] (A : Finset α) (c : α → K) : α → α → α → K :=
  fun x y z => if x = y ∧ y = z ∧ x ∈ A then c x else 0

lemma hasSliceRankLe_diagTensor {α : Type*} [DecidableEq α] (A : Finset α) (c : α → K) :
    HasSliceRankLe (diagTensor A c) A.card := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨fun i x y z => (if x = (e i).1 then c (e i).1 else 0) *
      (if y = (e i).1 ∧ z = (e i).1 then (1 : K) else 0), ?_, ?_⟩
  · intro i
    exact Or.inl ⟨fun x => if x = (e i).1 then c (e i).1 else 0,
                  fun y z => if y = (e i).1 ∧ z = (e i).1 then (1 : K) else 0,
                  fun _ _ _ => rfl⟩
  · intro x y z
    rw [Equiv.sum_comp e (fun a : A =>
      (if x = a.1 then c a.1 else 0) * (if y = a.1 ∧ z = a.1 then (1 : K) else 0))]
    rw [Finset.sum_coe_sort A (fun a =>
      (if x = a then c a else 0) * (if y = a ∧ z = a then (1 : K) else 0))]
    unfold diagTensor
    by_cases h : x = y ∧ y = z ∧ x ∈ A
    · rcases h with ⟨rfl, rfl, hxA⟩
      simp only [hxA, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have : x ≠ a := Ne.symm hax
        simp [this]
      · intro hnot; exact (hnot hxA).elim
    · simp only [h, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      by_cases hxa : x = a
      · subst hxa
        have hnotyz : ¬ (y = x ∧ z = x) := by
          intro ⟨hy, hz⟩
          exact h ⟨hy.symm, hy.trans hz.symm, ha⟩
        simp [hnotyz]
      · simp [hxa]

lemma hasFiniteSliceRank_diagTensor {α : Type*} [DecidableEq α] (A : Finset α) (c : α → K) :
    HasFiniteSliceRank (diagTensor A c) :=
  ⟨A.card, hasSliceRankLe_diagTensor A c⟩

lemma sliceRank_diag_le_card {α : Type*} [DecidableEq α] (A : Finset α) (c : α → K) :
    sliceRank (diagTensor A c) ≤ A.card :=
  sliceRank_le_of_hasSliceRankLe (hasSliceRankLe_diagTensor A c)

/-- Core linear-algebra lower bound in Tao's Diagonal Slice-Rank Lemma: any 3-mode slice
decomposition of a nondegenerate diagonal tensor on `A` uses at least `A.card` slices. -/
lemma card_le_of_hasSliceDecomp_diag {α : Type*} [DecidableEq α]
    (A : Finset α) (c : α → K) (hc : ∀ a ∈ A, c a ≠ 0)
    {r₁ r₂ r₃ : ℕ} (h : HasSliceDecomp (diagTensor A c) r₁ r₂ r₃) :
    A.card ≤ r₁ + r₂ + r₃ := by
  classical
  rcases h with ⟨f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  -- Step 1: Kernel of the mode-1 evaluation map L₁ : (A → K) →ₗ[K] (Fin r₁ → K)
  let L₁ : (A → K) →ₗ[K] (Fin r₁ → K) :=
    { toFun := fun v i => ∑ x : A, v x * f₁ i x.1
      map_add' := fun u v => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by ext i; simp [mul_assoc, Finset.mul_sum] }
  let W : Submodule K (A → K) := LinearMap.ker L₁
  have hrank_nullity : Module.finrank K (LinearMap.range L₁) + Module.finrank K W = A.card := by
    have := Submodule.finrank_quotient_add_finrank (LinearMap.ker L₁)
    rw [LinearEquiv.finrank_eq L₁.quotKerEquivRange, Module.finrank_pi K, Fintype.card_coe] at this
    exact this
  have hrange_le : Module.finrank K (LinearMap.range L₁) ≤ r₁ := by
    calc Module.finrank K (LinearMap.range L₁)
        ≤ Module.finrank K (Fin r₁ → K) := Submodule.finrank_le _
      _ = r₁ := by rw [Module.finrank_pi K, Fintype.card_fin]
  -- Step 2: Pick v ∈ W = ker L₁ with |supp(v)| ≥ finrank K W
  rcases exists_mem_card_support_ge_finrank W with ⟨v, hvW, hv_supp⟩
  let S : Finset A := Finset.univ.filter (fun x : A => v x ≠ 0)
  have hv_supp' : Module.finrank K W ≤ S.card := hv_supp
  have hA_le_Sr1 : A.card ≤ S.card + r₁ := by omega
  have hv_kill : ∀ i : Fin r₁, ∑ x : A, v x * f₁ i x.1 = 0 := fun i =>
    congrFun (LinearMap.mem_ker.mp hvW) i
  -- Step 3: Contract mode 1 with v to get matrix M y z = ∑ x : A, v x * diagTensor A c x y z
  let M : A → A → K := fun y z => ∑ x : A, v x * diagTensor A c x.1 y.1 z.1
  have hM_diag : ∀ y z : A, M y z = if y = z then v y * c y.1 else 0 := by
    intro y z
    unfold M diagTensor
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single y]
      · simp [y.2]
      · intro x _ hxy
        have hxne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        simp [hxne]
      · intro hnot; exact (hnot (Finset.mem_univ y)).elim
    · simp only [hyz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      have hyzne : y.1 ≠ z.1 := fun h => hyz (Subtype.ext h)
      simp [hyzne]
  -- Define φ : (A → K) →ₗ[K] (A → K) via (φ u) z = ∑ y : A, u y * M y z
  let φ : (A → K) →ₗ[K] (A → K) :=
    { toFun := fun u z => ∑ y : A, u y * M y z
      map_add' := fun u₁ u₂ => by ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by ext z; simp [mul_assoc, Finset.mul_sum] }
  -- Step 4: Lower bound S.card ≤ finrank (range φ) via injection on S-supported vectors
  let ιS : (S → K) →ₗ[K] (A → K) :=
    { toFun := fun u y => if h : y ∈ S then u ⟨y, h⟩ else 0
      map_add' := fun u₁ u₂ => by
        ext y; by_cases h : y ∈ S <;> simp [h]
      map_smul' := fun a u => by
        ext y; by_cases h : y ∈ S <;> simp [h] }
  let ψ : (S → K) →ₗ[K] LinearMap.range φ :=
    (φ.rangeRestrict).comp ιS
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext ⟨z, hzS⟩
    have hφz : φ (ιS u) z = 0 := congrFun (congrArg Subtype.val hu) z
    have hφ_eval : φ (ιS u) z = u ⟨z, hzS⟩ * (v z * c z.1) := by
      change ∑ y : A, ιS u y * M y z = _
      simp_rw [hM_diag]
      rw [Finset.sum_eq_single z]
      · simp [ιS, hzS]
      · intro y _ hyz
        simp [hyz]
      · intro hnot; exact (hnot (Finset.mem_univ z)).elim
    rw [hφ_eval] at hφz
    have hvz : v z ≠ 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
      exact hzS
    have hcz : c z.1 ≠ 0 := hc z.1 z.2
    exact (mul_eq_zero.mp hφz).resolve_right (mul_ne_zero hvz hcz)
  have hS_le_rank : S.card ≤ Module.finrank K (LinearMap.range φ) := by
    have := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_pi K, Fintype.card_coe] at this
    exact this
  -- Step 5: Upper bound finrank (range φ) ≤ r₂ + r₃ by factoring φ through (Fin r₂ → K) × (Fin r₃ → K)
  let h₂ : Fin r₂ → A → K := fun j z => ∑ x : A, v x * g₂ j x.1 z.1
  let h₃ : Fin r₃ → A → K := fun k y => ∑ x : A, v x * g₃ k x.1 y.1
  have hM_factor : ∀ y z : A, M y z =
      (∑ j : Fin r₂, f₂ j y.1 * h₂ j z) + (∑ k : Fin r₃, h₃ k y * f₃ k z.1) := by
    intro y z
    unfold M
    simp_rw [hT, mul_add, Finset.sum_add_distrib]
    have hkill1 : ∑ x : A, v x * ∑ i : Fin r₁, f₁ i x.1 * g₁ i y.1 z.1 = 0 := by
      calc ∑ x : A, v x * ∑ i : Fin r₁, f₁ i x.1 * g₁ i y.1 z.1
          = ∑ x : A, ∑ i : Fin r₁, (v x * f₁ i x.1) * g₁ i y.1 z.1 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin r₁, ∑ x : A, (v x * f₁ i x.1) * g₁ i y.1 z.1 := Finset.sum_comm
        _ = ∑ i : Fin r₁, (∑ x : A, v x * f₁ i x.1) * g₁ i y.1 z.1 := by
              refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
        _ = 0 := by simp_rw [hv_kill]; simp
    have hterm2 : ∑ x : A, v x * ∑ j : Fin r₂, f₂ j y.1 * g₂ j x.1 z.1 =
        ∑ j : Fin r₂, f₂ j y.1 * h₂ j z := by
      calc ∑ x : A, v x * ∑ j : Fin r₂, f₂ j y.1 * g₂ j x.1 z.1
          = ∑ x : A, ∑ j : Fin r₂, f₂ j y.1 * (v x * g₂ j x.1 z.1) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin r₂, ∑ x : A, f₂ j y.1 * (v x * g₂ j x.1 z.1) := Finset.sum_comm
        _ = ∑ j : Fin r₂, f₂ j y.1 * h₂ j z := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    have hterm3 : ∑ x : A, v x * ∑ k : Fin r₃, f₃ k z.1 * g₃ k x.1 y.1 =
        ∑ k : Fin r₃, h₃ k y * f₃ k z.1 := by
      calc ∑ x : A, v x * ∑ k : Fin r₃, f₃ k z.1 * g₃ k x.1 y.1
          = ∑ x : A, ∑ k : Fin r₃, (v x * g₃ k x.1 y.1) * f₃ k z.1 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin r₃, ∑ x : A, (v x * g₃ k x.1 y.1) * f₃ k z.1 := Finset.sum_comm
        _ = ∑ k : Fin r₃, h₃ k y * f₃ k z.1 := by
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).symm
    rw [hkill1, zero_add, hterm2, hterm3]
  let E : (A → K) →ₗ[K] (Fin r₂ → K) × (Fin r₃ → K) :=
    { toFun := fun u => (fun j => ∑ y : A, u y * f₂ j y.1, fun k => ∑ y : A, u y * h₃ k y)
      map_add' := fun u₁ u₂ => by
        ext i <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        ext i <;> simp [mul_assoc, Finset.mul_sum] }
  let D : (Fin r₂ → K) × (Fin r₃ → K) →ₗ[K] (A → K) :=
    { toFun := fun pq z => (∑ j : Fin r₂, pq.1 j * h₂ j z) + (∑ k : Fin r₃, pq.2 k * f₃ k z.1)
      map_add' := fun p₁ p₂ => by
        ext z
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun a p => by
        ext z
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum, ← mul_add] }
  have hφ_eq : φ = D.comp E := by
    apply LinearMap.ext
    intro u
    ext z
    change ∑ y : A, u y * M y z = _
    simp_rw [hM_factor, mul_add, Finset.sum_add_distrib]
    congr 1
    · calc ∑ y : A, u y * ∑ j : Fin r₂, f₂ j y.1 * h₂ j z
          = ∑ y : A, ∑ j : Fin r₂, (u y * f₂ j y.1) * h₂ j z := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin r₂, ∑ y : A, (u y * f₂ j y.1) * h₂ j z := Finset.sum_comm
        _ = ∑ j : Fin r₂, (∑ y : A, u y * f₂ j y.1) * h₂ j z := by
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    · calc ∑ y : A, u y * ∑ k : Fin r₃, h₃ k y * f₃ k z.1
          = ∑ y : A, ∑ k : Fin r₃, (u y * h₃ k y) * f₃ k z.1 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin r₃, ∑ y : A, (u y * h₃ k y) * f₃ k z.1 := Finset.sum_comm
        _ = ∑ k : Fin r₃, (∑ y : A, u y * h₃ k y) * f₃ k z.1 := by
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).symm
  have hrank_le : Module.finrank K (LinearMap.range φ) ≤ r₂ + r₃ := by
    have hsub : LinearMap.range φ ≤ LinearMap.range D := by
      rw [hφ_eq]
      exact LinearMap.range_comp_le_range E D
    calc Module.finrank K (LinearMap.range φ)
        ≤ Module.finrank K (LinearMap.range D) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank K ((Fin r₂ → K) × (Fin r₃ → K)) := LinearMap.finrank_range_le D
      _ = r₂ + r₃ := by rw [Module.finrank_prod, Module.finrank_pi K, Module.finrank_pi K,
            Fintype.card_fin, Fintype.card_fin]
  omega

/-- Lower bound of Tao's Diagonal Slice-Rank Lemma. -/
theorem card_le_sliceRank_diag {α : Type*} [DecidableEq α]
    (A : Finset α) (c : α → K) (hc : ∀ a ∈ A, c a ≠ 0) :
    A.card ≤ sliceRank (diagTensor A c) := by
  apply le_sliceRank_of_forall (hasFiniteSliceRank_diagTensor A c)
  intro r hr
  rcases exists_hasSliceDecomp_of_hasSliceRankLe hr with ⟨r₁, r₂, r₃, rfl, hdecomp⟩
  exact card_le_of_hasSliceDecomp_diag A c hc hdecomp

/-- **Tao's Diagonal Slice-Rank Lemma**: for any finite set `A : Finset α` and scalars `c : α → K`
that are nonzero on `A`, the slice rank of the diagonal 3-tensor `diagTensor A c` equals `A.card`. -/
theorem sliceRank_diag_eq_card {α : Type*} [DecidableEq α]
    (A : Finset α) (c : α → K) (hc : ∀ a ∈ A, c a ≠ 0) :
    sliceRank (diagTensor A c) = A.card :=
  le_antisymm (sliceRank_diag_le_card A c) (card_le_sliceRank_diag A c hc)

end TaoDiagonalLemma

end EllenbergGijswijt
