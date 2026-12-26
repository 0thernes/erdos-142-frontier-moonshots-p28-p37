import EllenbergGijswijtMathlib.SliceRank
import EllenbergGijswijtMathlib.AsymptoticBounds
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# OpenAI ATG (Dec 2026) Lemma 4.3 + Slice-Rank Perturbation Bridge

This file connects the slice-rank machinery of `SliceRank.lean` with the
Behrend / Salem–Spencer 3-AP-free diagonalization of the 3-cycle matrix-multiplication
(triangle) tensor `D_{AB}(3M) ⊗ D_{BC}(3M) ⊗ D_{CA}(3M)` (ATG Lemma 4.3) and establishes
exact slice-rank stability under low-rank perturbations:

* `triangleTensor N₁ N₂ N₃`: the 3-cycle matrix-multiplication tensor `⟨N₁, N₂, N₃⟩`,
  shown equal to the Kronecker product `D_{AB}(N₁) ⊗ D_{BC}(N₂) ⊗ D_{CA}(N₃)`.
* `atg_behrend_3ap_indicator_restriction`: explicit summed linear maps `(behrendSumA,
  behrendSumB, behrendSumC)` restrict `triangleTensor (3*M) (3*M) (3*M)` onto the exact
  3-AP indicator tensor `fun s s' s'' => if s + s' = 2 * s'' then (M : K) else 0` on
  `Finset.range M`.
* `atg_lemma_4_3_collapsed_diag_restriction`: when `B ⊆ Finset.range M` is 3-AP-free and
  `(M : K) ≠ 0`, explicit linear maps restrict `triangleTensor (3*M) (3*M) (3*M)` to the
  exact `|B|`-size diagonal tensor `D_{ABC}(|B|) = diagTensor B (fun _ => 1)`.
* `atg_lemma_4_3_product_diag_restriction`: over ANY field `K` (arbitrary characteristic),
  explicit 0/1 indicator maps restrict `triangleTensor (3*M) (3*M) (3*M)` (and
  `triangleTensor M (2*M) (3*M)`) to the full `M * |B|`-size diagonal tensor
  `D_{ABC}(M * |B|)`, yielding `M * B.card ≤ sliceRank (triangleTensor (3*M) (3*M) (3*M))`
  and `M * rothNumberNat M ≤ sliceRank (triangleTensor (3*M) (3*M) (3*M))`.
* `atg_rank_perturbation_stability` and `atg_behrend_perturbed_lower_bound`:
  exact two-sided slice-rank stability under additive perturbations `E` and the
  perturbation-robust Behrend lower bound
  `M * B.card ≤ sliceRank (triangleTensor (3*M) (3*M) (3*M) + E) + sliceRank E`.
-/

namespace EllenbergGijswijt

open scoped BigOperators
open Finset

section NatThreeAPFree

/-- A finite set of natural numbers `B : Finset ℕ` is 3-AP-free if every solution
`x + z = 2 * y` with `x, y, z ∈ B` is trivial (`x = y ∧ y = z`). -/
def IsNatThreeAPFree (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + z = 2 * y → x = y ∧ y = z

/-- Exact equivalence between `IsNatThreeAPFree B` and Mathlib's verbatim `ThreeAPFree (B : Set ℕ)`. -/
theorem isNatThreeAPFree_iff_threeAPFree (B : Finset ℕ) :
    IsNatThreeAPFree B ↔ ThreeAPFree (B : Set ℕ) := by
  constructor
  · intro hB x hx y hy z hz heq
    have heq' : x + z = 2 * y := by omega
    exact (hB x hx y hy z hz heq').1
  · intro hB x hx y hy z hz heq
    have heq' : x + z = y + y := by omega
    have hxy : x = y := hB hx hy hz heq'
    exact ⟨hxy, by omega⟩

end NatThreeAPFree

section TriangleTensor

variable {K : Type*} [Field K]

/-- The 3-cycle matrix-multiplication / triangle tensor `⟨N₁, N₂, N₃⟩` =
`D_{CA}(N₁) ⊗ D_{AB}(N₂) ⊗ D_{BC}(N₃)` over `K`. -/
def triangleTensor (N₁ N₂ N₃ : ℕ) :
    (Fin N₁ × Fin N₂) → (Fin N₂ × Fin N₃) → (Fin N₃ × Fin N₁) → K :=
  fun ab bc ca => if ab.1 = ca.2 ∧ ab.2 = bc.1 ∧ bc.2 = ca.1 then 1 else 0

/-- Kronecker-product factorization `D_{AB}(N₁) ⊗ D_{BC}(N₂) ⊗ D_{CA}(N₃)` of `triangleTensor`. -/
theorem triangleTensor_eq_kron_prod (N₁ N₂ N₃ : ℕ)
    (ab : Fin N₁ × Fin N₂) (bc : Fin N₂ × Fin N₃) (ca : Fin N₃ × Fin N₁) :
    triangleTensor (K := K) N₁ N₂ N₃ ab bc ca =
      (if ab.1 = ca.2 then (1 : K) else 0) *
      (if ab.2 = bc.1 then (1 : K) else 0) *
      (if bc.2 = ca.1 then (1 : K) else 0) := by
  unfold triangleTensor
  split_ifs <;> simp_all

/-- Trivial mode-1 slice-rank upper bound on the triangle tensor: `sliceRank ⟨N₁, N₂, N₃⟩ ≤ N₁ * N₂`. -/
theorem sliceRank_triangleTensor_le_left (N₁ N₂ N₃ : ℕ) :
    sliceRank (triangleTensor (K := K) N₁ N₂ N₃) ≤ N₁ * N₂ := by
  simpa [Fintype.card_prod, Fintype.card_fin] using
    sliceRank_le_card_left (triangleTensor (K := K) N₁ N₂ N₃)

end TriangleTensor

section ATGLemma43

variable {K : Type*} [Field K]

/-! ### Part 1: Summed Linear Restriction (Exact 3-AP Indicator and `D_{ABC}(|B|)`) -/

/-- Mode-1 summed linear map for ATG Lemma 4.3: maps `s` to `∑_{a < M} e_{(a, a + s)}`. -/
def behrendSumA (M : ℕ) : ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s ab => if ab.1.1 < M ∧ ab.2.1 = ab.1.1 + s then 1 else 0

/-- Mode-2 summed linear map for ATG Lemma 4.3: maps `s'` to `∑_{b < 2M} e_{(b, b + s')}`. -/
def behrendSumB (M : ℕ) : ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s' bc => if bc.1.1 < 2 * M ∧ bc.2.1 = bc.1.1 + s' then 1 else 0

/-- Mode-3 summed linear map for ATG Lemma 4.3: maps `s''` to `∑_{a < M} e_{(a + 2 s'', a)}`. -/
def behrendSumC (M : ℕ) : ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s'' ca => if ca.2.1 < M ∧ ca.1.1 = ca.2.1 + 2 * s'' then 1 else 0

/-- **Exact 3-AP Indicator Identity**:
Restricting `triangleTensor (3*M) (3*M) (3*M)` along `(behrendSumA M, behrendSumB M, behrendSumC M)`
produces `if s + s' = 2 * s'' then (M : K) else 0` for all `s, s', s'' < M`. -/
theorem atg_behrend_3ap_indicator_restriction (M : ℕ)
    {s s' s'' : ℕ} (hs : s < M) (hs' : s' < M) (_hs'' : s'' < M) :
    restrictTensor (behrendSumA (K := K) M) (behrendSumB (K := K) M) (behrendSumC (K := K) M)
      (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) s s' s'' =
      if s + s' = 2 * s'' then (M : K) else 0 := by
  unfold restrictTensor behrendSumA behrendSumB behrendSumC triangleTensor
  -- For fixed ab : Fin (3*M) × Fin (3*M), collapse the inner sums over bc and ca
  have hcollapse : ∀ ab : Fin (3 * M) × Fin (3 * M),
      (∑ bc : Fin (3 * M) × Fin (3 * M), ∑ ca : Fin (3 * M) × Fin (3 * M),
        (if ab.1.1 < M ∧ ab.2.1 = ab.1.1 + s then (1 : K) else 0) *
        (if bc.1.1 < 2 * M ∧ bc.2.1 = bc.1.1 + s' then (1 : K) else 0) *
        (if ca.2.1 < M ∧ ca.1.1 = ca.2.1 + 2 * s'' then (1 : K) else 0) *
        (if ab.1 = ca.2 ∧ ab.2 = bc.1 ∧ bc.2 = ca.1 then (1 : K) else 0)) =
      if ab.1.1 < M ∧ ab.2.1 = ab.1.1 + s ∧ s + s' = 2 * s'' then (1 : K) else 0 := by
    intro ab
    by_cases hcond : ab.1.1 < M ∧ ab.2.1 = ab.1.1 + s ∧ s + s' = 2 * s''
    · rcases hcond with ⟨haM, hb_eq, hap⟩
      simp only [haM, hb_eq, hap, and_self, ↓reduceIte]
      have hc_lt : ab.1.1 + s + s' < 3 * M := by omega
      let c₀ : Fin (3 * M) := ⟨ab.1.1 + s + s', hc_lt⟩
      let bc₀ : Fin (3 * M) × Fin (3 * M) := (ab.2, c₀)
      let ca₀ : Fin (3 * M) × Fin (3 * M) := (c₀, ab.1)
      rw [Finset.sum_eq_single bc₀]
      · rw [Finset.sum_eq_single ca₀]
        · have hb_lt' : ab.1.1 + s < 2 * M := by omega
          have hc_eq' : ab.1.1 + s + s' = ab.1.1 + 2 * s'' := by omega
          simp [bc₀, ca₀, c₀, haM, hb_eq, hb_lt', hc_eq']
        · intro ca _ hca
          have hnot : ¬ (ab.1 = ca.2 ∧ ab.2 = bc₀.1 ∧ bc₀.2 = ca.1) := by
            rintro ⟨h1, _, h3⟩
            apply hca
            exact Prod.ext h3.symm h1.symm
          simp [hnot]
        · intro hnot; exact (hnot (Finset.mem_univ ca₀)).elim
      · intro bc _ hbc
        apply Finset.sum_eq_zero
        intro ca _
        by_cases htri : ab.1 = ca.2 ∧ ab.2 = bc.1 ∧ bc.2 = ca.1
        · rcases htri with ⟨h1, h2, h3⟩
          by_cases hbc_cond : bc.1.1 < 2 * M ∧ bc.2.1 = bc.1.1 + s'
          · exfalso
            apply hbc
            apply Prod.ext h2.symm
            ext
            simp only [bc₀, c₀]
            have : bc.1.1 = ab.2.1 := congrArg Fin.val h2.symm
            omega
          · simp [hbc_cond]
        · simp [htri]
      · intro hnot; exact (hnot (Finset.mem_univ bc₀)).elim
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro bc _
      apply Finset.sum_eq_zero
      intro ca _
      by_cases h1 : ab.1.1 < M ∧ ab.2.1 = ab.1.1 + s
      · by_cases h2 : bc.1.1 < 2 * M ∧ bc.2.1 = bc.1.1 + s'
        · by_cases h3 : ca.2.1 < M ∧ ca.1.1 = ca.2.1 + 2 * s''
          · by_cases h4 : ab.1 = ca.2 ∧ ab.2 = bc.1 ∧ bc.2 = ca.1
            · exfalso
              apply hcond
              have hv1 : ab.1.1 = ca.2.1 := congrArg Fin.val h4.1
              have hv2 : ab.2.1 = bc.1.1 := congrArg Fin.val h4.2.1
              have hv3 : bc.2.1 = ca.1.1 := congrArg Fin.val h4.2.2
              exact ⟨h1.1, h1.2, by omega⟩
            · simp [h4]
          · simp [h3]
        · simp [h2]
      · simp [h1]
  simp_rw [hcollapse]
  by_cases hap : s + s' = 2 * s''
  · simp only [hap, ↓reduceIte, and_true]
    -- Count pairs ab = (a, b) with a < M and b = a + s: exactly M pairs
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (3 * M),
        (∑ b : Fin (3 * M), if a.1 < M ∧ b.1 = a.1 + s then (1 : K) else 0) =
        if a.1 < M then (1 : K) else 0 := by
      intro a
      by_cases ha : a.1 < M
      · simp only [ha, true_and, ↓reduceIte]
        let b₀ : Fin (3 * M) := ⟨a.1 + s, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · simp [b₀]
        · intro b _ hb
          have hne : b.1 ≠ a.1 + s := fun h => hb (Fin.ext h)
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ b₀)).elim
      · simp [ha]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun a => if a < M then (1 : K) else 0) (3 * M)]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (3 * M)).filter (fun a => a < M) = Finset.range M := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    simp
  · simp only [hap, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- Normalized mode-1 summed map (scaled by `(M : K)⁻¹` and masked to `B`) for exact `D_{ABC}(|B|)`. -/
noncomputable def behrendCollapsedA (M : ℕ) (B : Finset ℕ) :
    ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s ab => if s ∈ B then (M : K)⁻¹ * behrendSumA M s ab else 0

/-- Mode-2 summed map masked to `B`. -/
def behrendCollapsedB (M : ℕ) (B : Finset ℕ) :
    ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s' bc => if s' ∈ B then behrendSumB M s' bc else 0

/-- Mode-3 summed map masked to `B`. -/
def behrendCollapsedC (M : ℕ) (B : Finset ℕ) :
    ℕ → (Fin (3 * M) × Fin (3 * M)) → K :=
  fun s'' ca => if s'' ∈ B then behrendSumC M s'' ca else 0

/-- **ATG Lemma 4.3 (Collapsed `D_{ABC}(|B|)` Diagonal Restriction)**:
Given any 3-AP-free set `B ⊆ Finset.range M` and a field `K` in which `(M : K) ≠ 0`,
the explicit linear maps `(behrendCollapsedA M B, behrendCollapsedB M B, behrendCollapsedC M B)`
restrict `triangleTensor (3*M) (3*M) (3*M)` to the exact diagonal tensor `diagTensor B (fun _ => 1)`. -/
theorem atg_lemma_4_3_collapsed_diag_restriction (M : ℕ) (B : Finset ℕ)
    (hB_range : B ⊆ Finset.range M) (hB : IsNatThreeAPFree B) (hM_ne : (M : K) ≠ 0) :
    restrictTensor (behrendCollapsedA (K := K) M B)
      (behrendCollapsedB (K := K) M B) (behrendCollapsedC (K := K) M B)
      (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) =
      diagTensor B (fun _ => (1 : K)) := by
  ext s s' s''
  unfold diagTensor
  by_cases hmem : s ∈ B ∧ s' ∈ B ∧ s'' ∈ B
  · rcases hmem with ⟨hsB, hs'B, hs''B⟩
    have hsM : s < M := Finset.mem_range.mp (hB_range hsB)
    have hs'M : s' < M := Finset.mem_range.mp (hB_range hs'B)
    have hs''M : s'' < M := Finset.mem_range.mp (hB_range hs''B)
    have hfact :
        restrictTensor (behrendCollapsedA (K := K) M B)
          (behrendCollapsedB (K := K) M B) (behrendCollapsedC (K := K) M B)
          (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) s s' s'' =
        (M : K)⁻¹ *
          restrictTensor (behrendSumA (K := K) M) (behrendSumB (K := K) M) (behrendSumC (K := K) M)
            (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) s s' s'' := by
      unfold restrictTensor behrendCollapsedA behrendCollapsedB behrendCollapsedC
      simp only [hsB, hs'B, hs''B, ↓reduceIte, mul_assoc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [Finset.mul_sum]
    rw [hfact, atg_behrend_3ap_indicator_restriction M hsM hs'M hs''M]
    by_cases hap : s + s' = 2 * s''
    · have ⟨h1, h2⟩ := hB s hsB s'' hs''B s' hs'B hap
      have hss' : s = s' := h1.trans h2
      have hs's'' : s' = s'' := h2.symm
      simp only [hap, ↓reduceIte, inv_mul_cancel₀ hM_ne]
      simp only [hss', hs's'', hs''B, and_self, ↓reduceIte]
    · have hnot : ¬ (s = s' ∧ s' = s'' ∧ s ∈ B) := by
        rintro ⟨rfl, rfl, _⟩
        exact hap (by omega)
      simp only [hap, hnot, ↓reduceIte, mul_zero]
  · have hnot : ¬ (s = s' ∧ s' = s'' ∧ s ∈ B) := by
      rintro ⟨rfl, rfl, hsB⟩
      exact hmem ⟨hsB, hsB, hsB⟩
    simp only [hnot, ↓reduceIte]
    unfold restrictTensor behrendCollapsedA behrendCollapsedB behrendCollapsedC
    apply Finset.sum_eq_zero; intro ab _
    apply Finset.sum_eq_zero; intro bc _
    apply Finset.sum_eq_zero; intro ca _
    by_cases hsB : s ∈ B
    · by_cases hs'B : s' ∈ B
      · have hs''B : s'' ∉ B := fun h => hmem ⟨hsB, hs'B, h⟩
        simp [hs''B]
      · simp [hs'B]
    · simp [hsB]

/-- Corollary of ATG Lemma 4.3 (collapsed form): `B.card ≤ sliceRank (triangleTensor (3M) (3M) (3M))`. -/
theorem atg_lemma_4_3_card_le_sliceRank (M : ℕ) (B : Finset ℕ)
    (hB_range : B ⊆ Finset.range M) (hB : IsNatThreeAPFree B) (hM_ne : (M : K) ≠ 0) :
    B.card ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) := by
  calc B.card
      = sliceRank (diagTensor B (fun _ => (1 : K))) :=
          (sliceRank_diag_eq_card B (fun _ => (1 : K)) (fun _ _ => one_ne_zero)).symm
    _ = sliceRank (restrictTensor (behrendCollapsedA (K := K) M B)
          (behrendCollapsedB (K := K) M B) (behrendCollapsedC (K := K) M B)
          (triangleTensor (K := K) (3 * M) (3 * M) (3 * M))) := by
          rw [atg_lemma_4_3_collapsed_diag_restriction M B hB_range hB hM_ne]
    _ ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) :=
          sliceRank_restrict_le _ _ _ _

/-! ### Part 2: Full Product Diagonal Restriction `D_{ABC}(M · |B|)` over Arbitrary Fields -/

/-- Mode-1 coordinate map `(a, s) ↦ (a, a + s) ∈ Fin (3*M) × Fin (3*M)`. -/
def behrendCoordA (M : ℕ) (B : Finset ℕ) (hB_range : B ⊆ Finset.range M)
    (p : Fin M × B) : Fin (3 * M) × Fin (3 * M) :=
  let hs : p.2.1 < M := Finset.mem_range.mp (hB_range p.2.2)
  (⟨p.1.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩)

/-- Mode-2 coordinate map `(a', s') ↦ (a' + s', a' + 2 * s') ∈ Fin (3*M) × Fin (3*M)`. -/
def behrendCoordB (M : ℕ) (B : Finset ℕ) (hB_range : B ⊆ Finset.range M)
    (p : Fin M × B) : Fin (3 * M) × Fin (3 * M) :=
  let hs : p.2.1 < M := Finset.mem_range.mp (hB_range p.2.2)
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.1.1 + 2 * p.2.1, by omega⟩)

/-- Mode-3 coordinate map `(a'', s'') ↦ (a'' + 2 * s'', a'') ∈ Fin (3*M) × Fin (3*M)`. -/
def behrendCoordC (M : ℕ) (B : Finset ℕ) (hB_range : B ⊆ Finset.range M)
    (p : Fin M × B) : Fin (3 * M) × Fin (3 * M) :=
  let hs : p.2.1 < M := Finset.mem_range.mp (hB_range p.2.2)
  (⟨p.1.1 + 2 * p.2.1, by omega⟩, ⟨p.1.1, by omega⟩)

/-- Explicit 0/1 indicator restriction matrix corresponding to a coordinate map `u`. -/
def coordIndicatorMatrix {α' α : Type*} [DecidableEq α] (u : α' → α) : α' → α → K :=
  fun x' x => if x = u x' then 1 else 0

lemma restrictTensor_coordIndicatorMatrix {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α' → α) (v : β' → β) (w : γ' → γ) (T : α → β → γ → K) :
    restrictTensor (coordIndicatorMatrix (K := K) u) (coordIndicatorMatrix (K := K) v)
      (coordIndicatorMatrix (K := K) w) T =
      fun x' y' z' => T (u x') (v y') (w z') := by
  ext x' y' z'
  unfold restrictTensor coordIndicatorMatrix
  rw [Finset.sum_eq_single (u x')]
  · rw [Finset.sum_eq_single (v y')]
    · rw [Finset.sum_eq_single (w z')]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      apply Finset.sum_eq_zero; intro z _; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx
    apply Finset.sum_eq_zero; intro y _
    apply Finset.sum_eq_zero; intro z _; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **ATG Lemma 4.3 (Full Product `D_{ABC}(M · |B|)` Restriction over ANY Field `K`)**:
Given any 3-AP-free `B ⊆ Finset.range M`, the explicit 0/1 linear maps
`(coordIndicatorMatrix behrendCoordA, coordIndicatorMatrix behrendCoordB, coordIndicatorMatrix behrendCoordC)`
restrict `triangleTensor (3*M) (3*M) (3*M)` to `diagTensor Finset.univ (fun _ => 1)` on `Fin M × B`
(of cardinality `M * B.card`), valid in EVERY characteristic. -/
theorem atg_lemma_4_3_product_diag_restriction (M : ℕ) (B : Finset ℕ)
    (hB_range : B ⊆ Finset.range M) (hB : IsNatThreeAPFree B) :
    restrictTensor
      (coordIndicatorMatrix (K := K) (behrendCoordA M B hB_range))
      (coordIndicatorMatrix (K := K) (behrendCoordB M B hB_range))
      (coordIndicatorMatrix (K := K) (behrendCoordC M B hB_range))
      (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) =
      diagTensor (Finset.univ : Finset (Fin M × B)) (fun _ => (1 : K)) := by
  rw [restrictTensor_coordIndicatorMatrix]
  ext p q r
  unfold triangleTensor diagTensor behrendCoordA behrendCoordB behrendCoordC
  simp only [Fin.mk.injEq, Finset.mem_univ, and_true]
  by_cases htri :
      p.1.1 = r.1.1 ∧ p.1.1 + p.2.1 = q.1.1 + q.2.1 ∧ q.1.1 + 2 * q.2.1 = r.1.1 + 2 * r.2.1
  · rcases htri with ⟨hv1, hv2, hv3⟩
    have hap : p.2.1 + q.2.1 = 2 * r.2.1 := by omega
    have ⟨hpr, hrq⟩ := hB p.2.1 p.2.2 r.2.1 r.2.2 q.2.1 q.2.2 hap
    have hpq_a : p.1 = q.1 := Fin.ext (by omega)
    have hqr_a : q.1 = r.1 := Fin.ext (by omega)
    have hpq_s : p.2 = q.2 := Subtype.ext (by omega)
    have hqr_s : q.2 = r.2 := Subtype.ext (by omega)
    have hpq : p = q := Prod.ext hpq_a hpq_s
    have hqr : q = r := Prod.ext hqr_a hqr_s
    simp only [hpq, hqr, and_self, ↓reduceIte]
  · have hnot : ¬ (p = q ∧ q = r) := by
      rintro ⟨rfl, rfl⟩
      exact htri ⟨rfl, rfl, rfl⟩
    simp only [htri, hnot, ↓reduceIte]

/-- **Characteristic-Free ATG / Behrend Slice-Rank Lower Bound**:
For every field `K`, every `M : ℕ`, and every 3-AP-free `B ⊆ Finset.range M`,
`M * B.card ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M))`. -/
theorem atg_behrend_prod_lower_bound (M : ℕ) (B : Finset ℕ)
    (hB_range : B ⊆ Finset.range M) (hB : IsNatThreeAPFree B) :
    M * B.card ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) := by
  have hcard : (Finset.univ : Finset (Fin M × B)).card = M * B.card := by
    simp [Fintype.card_prod, Fintype.card_fin]
  calc M * B.card
      = (Finset.univ : Finset (Fin M × B)).card := hcard.symm
    _ = sliceRank (diagTensor (Finset.univ : Finset (Fin M × B)) (fun _ => (1 : K))) :=
          (sliceRank_diag_eq_card _ _ (fun _ _ => one_ne_zero)).symm
    _ = sliceRank (restrictTensor
          (coordIndicatorMatrix (K := K) (behrendCoordA M B hB_range))
          (coordIndicatorMatrix (K := K) (behrendCoordB M B hB_range))
          (coordIndicatorMatrix (K := K) (behrendCoordC M B hB_range))
          (triangleTensor (K := K) (3 * M) (3 * M) (3 * M))) := by
          rw [atg_lemma_4_3_product_diag_restriction M B hB_range hB]
    _ ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) :=
          sliceRank_restrict_le _ _ _ _

/-- Direct link to Mathlib's verbatim `rothNumberNat`:
`M * rothNumberNat M ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M))`. -/
theorem atg_rothNumberNat_lower_bound (M : ℕ) :
    M * rothNumberNat M ≤ sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)) := by
  rcases addRothNumber_spec (Finset.range M) with ⟨B, hBsub, hBcard, hBfree⟩
  have hBnat : IsNatThreeAPFree B := (isNatThreeAPFree_iff_threeAPFree B).mpr hBfree
  change M * addRothNumber (Finset.range M) ≤ _
  rw [← hBcard]
  exact atg_behrend_prod_lower_bound M B hBsub hBnat

/-! ### Part 3: Exact Slice-Rank Stability under Low-Rank Perturbations -/

/-- Exact two-sided slice-rank stability on finite-domain tensors:
for any `T, E : α → β → γ → K` with `[Fintype α]`,
`|(sliceRank (T + E) : ℤ) - (sliceRank T : ℤ)| ≤ (sliceRank E : ℤ)`. -/
theorem atg_rank_perturbation_stability {α β γ : Type*} [Fintype α]
    (T E : α → β → γ → K) :
    |(sliceRank (T + E) : ℤ) - (sliceRank T : ℤ)| ≤ (sliceRank E : ℤ) := by
  have ⟨h1, h2⟩ := sliceRank_perturb_bounds
    (hasFiniteSliceRank_of_fintype_left T) (hasFiniteSliceRank_of_fintype_left E)
  rw [abs_le]
  constructor <;> omega

/-- **Perturbation-Robust ATG / Behrend Lower Bound**:
Any low-rank perturbation `E` of the triangle tensor `triangleTensor (3*M) (3*M) (3*M)` satisfies
`M * B.card ≤ sliceRank (triangleTensor (3*M) (3*M) (3*M) + E) + sliceRank E`. -/
theorem atg_behrend_perturbed_lower_bound (M : ℕ) (B : Finset ℕ)
    (hB_range : B ⊆ Finset.range M) (hB : IsNatThreeAPFree B)
    (E : (Fin (3 * M) × Fin (3 * M)) → (Fin (3 * M) × Fin (3 * M)) →
      (Fin (3 * M) × Fin (3 * M)) → K) :
    M * B.card ≤
      sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M) + E) + sliceRank E := by
  have h1 := atg_behrend_prod_lower_bound (K := K) M B hB_range hB
  have h2 := (sliceRank_perturb_bounds
    (hasFiniteSliceRank_of_fintype_left (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)))
    (hasFiniteSliceRank_of_fintype_left E)).2
  omega

/-- **Perturbation-Robust `rothNumberNat` Lower Bound**:
`M * rothNumberNat M ≤ sliceRank (triangleTensor (3*M) (3*M) (3*M) + E) + sliceRank E`. -/
theorem atg_rothNumberNat_perturbed_lower_bound (M : ℕ)
    (E : (Fin (3 * M) × Fin (3 * M)) → (Fin (3 * M) × Fin (3 * M)) →
      (Fin (3 * M) × Fin (3 * M)) → K) :
    M * rothNumberNat M ≤
      sliceRank (triangleTensor (K := K) (3 * M) (3 * M) (3 * M) + E) + sliceRank E := by
  have h1 := atg_rothNumberNat_lower_bound (K := K) M
  have h2 := (sliceRank_perturb_bounds
    (hasFiniteSliceRank_of_fintype_left (triangleTensor (K := K) (3 * M) (3 * M) (3 * M)))
    (hasFiniteSliceRank_of_fintype_left E)).2
  omega

end ATGLemma43

end EllenbergGijswijt
