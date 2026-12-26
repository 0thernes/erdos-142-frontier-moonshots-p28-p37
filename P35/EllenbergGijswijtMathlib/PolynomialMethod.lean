import EllenbergGijswijtMathlib.SliceRank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Ellenberg–Gijswijt / Tao Polynomial Method over `(Fin n → ZMod p)`

This file formalizes:

* `IsThreeAPFree` on `Finset (Fin n → ZMod p)` and exact equivalence with Mathlib's verbatim
  `ThreeAPFree`.
* `IsCapSet` on `Finset (Fin n → ZMod 3)` and exact equivalence with `IsThreeAPFree` and
  `ThreeAPFree`.
* `monomialCount p n d`: the cardinality of `{e : Fin n → Fin p | ∑ i, (e i : ℕ) ≤ d}`.
* `egMvPolynomial p n : MvPolynomial (Fin 3 × Fin n) (ZMod p)` and its evaluation tensor
  `egTensor p n`, together with the `p = 3` cap-set polynomial identity.
* `sliceRank_egTensor_le`: `sliceRank (egTensor p n) ≤ 3 * monomialCount p n ((p - 1) * n / 3)`.
* `card_le_three_mul_monomialCount`: the Ellenberg–Gijswijt / Tao slice-rank bound
  `A.card ≤ 3 * monomialCount p n ((p - 1) * n / 3)` for every odd prime `p`, every `n : ℕ`,
  and every 3-AP-free subset `A ⊆ Fin n → ZMod p` (as well as `addRothNumber` over `Fin n → ZMod p`).
-/

namespace EllenbergGijswijt

open scoped BigOperators
open Finset

section ThreeAPAndCapSet

/-- A finite subset `A ⊆ (Fin n → ZMod p)` is 3-AP-free if every solution to `x + z = 2 • y`
in `A` is trivial (`x = y ∧ y = z`). -/
def IsThreeAPFree {p n : ℕ} (A : Finset (Fin n → ZMod p)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z

/-- A cap set in `(Fin n → ZMod 3)` is a subset containing no affine line, i.e.,
every triple `x, y, z ∈ A` with `x + y + z = 0` satisfies `x = y ∧ y = z`. -/
def IsCapSet {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

/-- Exact equivalence between `IsThreeAPFree A` and Mathlib's verbatim `ThreeAPFree (A : Set _)`. -/
theorem isThreeAPFree_iff_threeAPFree {p n : ℕ} (A : Finset (Fin n → ZMod p)) :
    IsThreeAPFree A ↔ ThreeAPFree (A : Set (Fin n → ZMod p)) := by
  constructor
  · intro hA x hx y hy z hz heq
    rw [← two_smul ℕ y] at heq
    exact (hA x hx y hy z hz heq).1
  · intro hA x hx y hy z hz heq
    have heq' : x + z = y + y := by rwa [two_smul] at heq
    have hxy : x = y := hA hx hy hz heq'
    refine ⟨hxy, ?_⟩
    subst hxy
    exact (add_left_cancel heq').symm

/-- In `(Fin n → ZMod 3)`, `x + y + z = 0` is equivalent to `x + z = 2 • y`. -/
lemma add_add_eq_zero_iff_three {n : ℕ} (x y z : Fin n → ZMod 3) :
    x + y + z = 0 ↔ x + z = 2 • y := by
  constructor
  · intro h
    ext i
    have hi : x i + y i + z i = 0 := congrFun h i
    change x i + z i = (2 • y) i
    rw [Pi.smul_apply, two_smul]
    have h3 : y i + y i + y i = 0 := by
      have hchar : (3 : ZMod 3) = 0 := rfl
      calc y i + y i + y i = (3 : ZMod 3) * y i := by ring
        _ = 0 * y i := by rw [hchar]
        _ = 0 := zero_mul _
    calc x i + z i = (x i + y i + z i) - y i := by ring
      _ = 0 - y i := by rw [hi]
      _ = (y i + y i + y i) - y i := by rw [h3]
      _ = y i + y i := by ring
  · intro h
    ext i
    have hi : x i + z i = y i + y i := by
      have := congrFun h i
      simpa [two_smul] using this
    change x i + y i + z i = 0
    have hchar : (3 : ZMod 3) = 0 := rfl
    calc x i + y i + z i = (x i + z i) + y i := by ring
      _ = (y i + y i) + y i := by rw [hi]
      _ = (3 : ZMod 3) * y i := by ring
      _ = 0 * y i := by rw [hchar]
      _ = 0 := zero_mul _

/-- Exact equivalence between `IsCapSet A` and `IsThreeAPFree A` in `(Fin n → ZMod 3)`. -/
theorem isCapSet_iff_isThreeAPFree {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    IsCapSet A ↔ IsThreeAPFree A := by
  constructor
  · intro hA x hx y hy z hz heq
    exact hA x hx y hy z hz ((add_add_eq_zero_iff_three x y z).mpr heq)
  · intro hA x hx y hy z hz heq
    exact hA x hx y hy z hz ((add_add_eq_zero_iff_three x y z).mp heq)

/-- Exact equivalence between `IsCapSet A` and Mathlib's verbatim `ThreeAPFree (A : Set _)`. -/
theorem isCapSet_iff_threeAPFree {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    IsCapSet A ↔ ThreeAPFree (A : Set (Fin n → ZMod 3)) :=
  (isCapSet_iff_isThreeAPFree A).trans (isThreeAPFree_iff_threeAPFree A)

end ThreeAPAndCapSet

section MonomialCount

/-- The set of exponent vectors `e : Fin n → Fin p` with total degree `∑ i, (e i : ℕ) ≤ d`. -/
def boundedExponents (p n d : ℕ) : Finset (Fin n → Fin p) :=
  Finset.univ.filter (fun e : Fin n → Fin p => (∑ i : Fin n, (e i : ℕ)) ≤ d)

/-- The truncated monomial count `m_p(n, d) = #{e : Fin n → Fin p | ∑ i, (e i : ℕ) ≤ d}`. -/
def monomialCount (p n d : ℕ) : ℕ :=
  (boundedExponents p n d).card

end MonomialCount

section PolynomialIndicator

/-- Variable packing `(Fin 3 × Fin n) → ZMod p` for `(x, y, z)`. -/
def packVars {p n : ℕ} (x y z : Fin n → ZMod p) : Fin 3 × Fin n → ZMod p
  | (⟨0, _⟩, i) => x i
  | (⟨1, _⟩, i) => y i
  | (⟨2, _⟩, i) => z i

/-- The Ellenberg–Gijswijt multivariate indicator polynomial over `ZMod p`:
`P(x, y, z) = ∏_{i : Fin n} (1 - (x_i + z_i - 2 y_i)^(p - 1))`. -/
noncomputable def egMvPolynomial (p n : ℕ) : MvPolynomial (Fin 3 × Fin n) (ZMod p) :=
  ∏ i : Fin n, (1 - (MvPolynomial.X (0, i) + MvPolynomial.X (2, i) - 2 * MvPolynomial.X (1, i)) ^ (p - 1))

/-- The specialized `p = 3` cap-set polynomial `∏_{i : Fin n} (1 - (x_i + y_i + z_i)^2)`. -/
noncomputable def capSetMvPolynomial (n : ℕ) : MvPolynomial (Fin 3 × Fin n) (ZMod 3) :=
  ∏ i : Fin n, (1 - (MvPolynomial.X (0, i) + MvPolynomial.X (1, i) + MvPolynomial.X (2, i)) ^ 2)

/-- For `p = 3`, `capSetMvPolynomial n` is identically equal to `egMvPolynomial 3 n`. -/
theorem capSetMvPolynomial_eq_egMvPolynomial (n : ℕ) :
    capSetMvPolynomial n = egMvPolynomial 3 n := by
  unfold capSetMvPolynomial egMvPolynomial
  refine Finset.prod_congr rfl fun i _ => ?_
  have hneg2 : -(2 : MvPolynomial (Fin 3 × Fin n) (ZMod 3)) = 1 := by
    have h2 : (2 : MvPolynomial (Fin 3 × Fin n) (ZMod 3)) = MvPolynomial.C (2 : ZMod 3) := by
      exact (map_ofNat MvPolynomial.C 2).symm
    rw [h2, ← map_neg]
    change MvPolynomial.C (1 : ZMod 3) = 1
    exact map_one MvPolynomial.C
  have hsub : MvPolynomial.X (0, i) + MvPolynomial.X (1, i) + MvPolynomial.X (2, i) =
      MvPolynomial.X (0, i) + MvPolynomial.X (2, i) -
      (2 : MvPolynomial (Fin 3 × Fin n) (ZMod 3)) * MvPolynomial.X (1, i) := by
    rw [sub_eq_add_neg, ← neg_mul, hneg2]
    ring
  rw [hsub]

/-- Evaluation 3-tensor of the Ellenberg–Gijswijt indicator polynomial on `Fin n → ZMod p`. -/
def egTensor (p n : ℕ) :
    (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p :=
  fun x y z => ∏ i : Fin n, (1 - (x i + z i - 2 * y i) ^ (p - 1))

/-- Evaluating `egMvPolynomial p n` at `(x, y, z)` yields `egTensor p n x y z`. -/
theorem eval_egMvPolynomial {p n : ℕ} (x y z : Fin n → ZMod p) :
    MvPolynomial.eval (packVars x y z) (egMvPolynomial p n) = egTensor p n x y z := by
  unfold egMvPolynomial egTensor
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [packVars]

lemma one_sub_pow_prime_sub_one {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (t : ZMod p) :
    1 - t ^ (p - 1) = if t = 0 then 1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [zero_pow (by omega : p - 1 ≠ 0)]
  · simp [ht, ZMod.pow_card_sub_one_eq_one ht]

/-- On `Fin n → ZMod p` for any prime `p ≥ 3`, `egTensor p n` is the exact indicator of `x + z = 2 • y`. -/
theorem egTensor_eq_indicator {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (x y z : Fin n → ZMod p) :
    egTensor p n x y z = if x + z = 2 • y then 1 else 0 := by
  unfold egTensor
  have h1 : ∀ i : Fin n, 1 - (x i + z i - 2 * y i) ^ (p - 1) =
      if x i + z i - 2 * y i = 0 then (1 : ZMod p) else 0 :=
    fun i => one_sub_pow_prime_sub_one hp (x i + z i - 2 * y i)
  simp_rw [h1]
  by_cases heq : x + z = 2 • y
  · simp only [heq, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi : x i + z i - 2 * y i = 0 := by
      have := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, two_smul] at this
      rw [this]; ring
    simp [hi]
  · simp only [heq, ↓reduceIte]
    have hex : ∃ i : Fin n, x i + z i - 2 * y i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply heq
      ext i
      have hi := sub_eq_zero.mp (hall i)
      simp only [Pi.add_apply, Pi.smul_apply, two_smul]
      rw [hi]; ring
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end PolynomialIndicator

section TrinomialAndSliceRankBound

/-- Trinomial expansion coefficient of `u^a * v^b * w^c` in `(u + w - 2 v)^(p - 1)`. -/
def trinomCoeff (p : ℕ) (a b c : Fin p) : ZMod p :=
  if (a : ℕ) + (b : ℕ) + (c : ℕ) = p - 1 then
    ((-2 : ZMod p) ^ (b : ℕ)) * (((p - 1).choose (b : ℕ) : ℕ) : ZMod p) *
      (((p - 1 - (b : ℕ)).choose (a : ℕ) : ℕ) : ZMod p)
  else 0

/-- Expansion coefficient of `u^a * v^b * w^c` in `1 - (u + w - 2 v)^(p - 1)`. -/
def factorCoeff (p : ℕ) (a b c : Fin p) : ZMod p :=
  (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 ∧ (c : ℕ) = 0 then (1 : ZMod p) else 0) - trinomCoeff p a b c

lemma factorCoeff_support {p : ℕ} (a b c : Fin p)
    (hne : factorCoeff p a b c ≠ 0) :
    (a : ℕ) + (b : ℕ) + (c : ℕ) ≤ p - 1 := by
  by_contra hgt
  apply hne
  unfold factorCoeff trinomCoeff
  have h1 : ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0 ∧ (c : ℕ) = 0) := by omega
  have h2 : ¬ ((a : ℕ) + (b : ℕ) + (c : ℕ) = p - 1) := by omega
  simp [h1, h2]

lemma trinom_expansion {p : ℕ} (hp : 3 ≤ p) (u v w : ZMod p) :
    (u + w - 2 * v) ^ (p - 1) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        trinomCoeff p a b c * u ^ (a : ℕ) * v ^ (b : ℕ) * w ^ (c : ℕ) := by
  have hp0 : p - 1 + 1 = p := by omega
  have hrewrite : u + w - 2 * v = (-2 * v) + (u + w) := by ring
  rw [hrewrite, add_pow (-2 * v) (u + w) (p - 1), hp0, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_pow u w (p - 1 - (b : ℕ))]
  have hmul : (-2 * v) ^ (b : ℕ) *
      (∑ m ∈ Finset.range (p - 1 - (b : ℕ) + 1),
        u ^ m * w ^ (p - 1 - (b : ℕ) - m) * ((p - 1 - (b : ℕ)).choose m : ZMod p)) *
      ((p - 1).choose (b : ℕ) : ZMod p) =
      ∑ m ∈ Finset.range (p - 1 - (b : ℕ) + 1),
        ((-2 : ZMod p) ^ (b : ℕ) * ((p - 1).choose (b : ℕ) : ZMod p) *
          ((p - 1 - (b : ℕ)).choose m : ZMod p)) *
          u ^ m * v ^ (b : ℕ) * w ^ (p - 1 - (b : ℕ) - m) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    ring
  rw [hmul]
  -- Evaluate the RHS sum over a, c : Fin p for fixed b : Fin p
  have hrhs_c : ∀ a : Fin p,
      (∑ c : Fin p, trinomCoeff p a b c * u ^ (a : ℕ) * v ^ (b : ℕ) * w ^ (c : ℕ)) =
      if (a : ℕ) ≤ p - 1 - (b : ℕ) then
        ((-2 : ZMod p) ^ (b : ℕ) * ((p - 1).choose (b : ℕ) : ZMod p) *
          ((p - 1 - (b : ℕ)).choose (a : ℕ) : ZMod p)) *
          u ^ (a : ℕ) * v ^ (b : ℕ) * w ^ (p - 1 - (b : ℕ) - (a : ℕ))
      else 0 := by
    intro a
    by_cases ha : (a : ℕ) ≤ p - 1 - (b : ℕ)
    · simp only [ha, ↓reduceIte]
      let c₀ : Fin p := ⟨p - 1 - (b : ℕ) - (a : ℕ), by omega⟩
      rw [Finset.sum_eq_single c₀]
      · unfold trinomCoeff
        have heq : (a : ℕ) + (b : ℕ) + (c₀ : ℕ) = p - 1 := by simp [c₀]; omega
        simp [heq, c₀]
      · intro c _ hne
        unfold trinomCoeff
        have hnot : (a : ℕ) + (b : ℕ) + (c : ℕ) ≠ p - 1 := by
          intro h
          apply hne
          ext
          simp only [c₀]
          omega
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ c₀)).elim
    · simp only [ha, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro c _
      unfold trinomCoeff
      have hnot : (a : ℕ) + (b : ℕ) + (c : ℕ) ≠ p - 1 := by omega
      simp [hnot]
  simp_rw [hrhs_c]
  rw [Fin.sum_univ_eq_sum_range (fun m =>
    if m ≤ p - 1 - (b : ℕ) then
      ((-2 : ZMod p) ^ (b : ℕ) * ((p - 1).choose (b : ℕ) : ZMod p) *
        ((p - 1 - (b : ℕ)).choose m : ZMod p)) *
        u ^ m * v ^ (b : ℕ) * w ^ (p - 1 - (b : ℕ) - m)
    else 0) p]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range p).filter (fun m => m ≤ p - 1 - (b : ℕ)) =
      Finset.range (p - 1 - (b : ℕ) + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

lemma factor_expansion {p : ℕ} (hp : 3 ≤ p) (u v w : ZMod p) :
    1 - (u + w - 2 * v) ^ (p - 1) =
      ∑ t : Fin p × Fin p × Fin p,
        factorCoeff p t.1 t.2.1 t.2.2 *
          u ^ (t.1 : ℕ) * v ^ (t.2.1 : ℕ) * w ^ (t.2.2 : ℕ) := by
  have hp_pos : 0 < p := by omega
  let z0 : Fin p := ⟨0, hp_pos⟩
  have h1 : (1 : ZMod p) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 ∧ (c : ℕ) = 0 then (1 : ZMod p) else 0) *
          u ^ (a : ℕ) * v ^ (b : ℕ) * w ^ (c : ℕ) := by
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single z0]
        · simp [z0]
        · intro c _ hcz
          have hne : (c : ℕ) ≠ 0 := fun h => hcz (Fin.ext h)
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ z0)).elim
      · intro b _ hbz
        apply Finset.sum_eq_zero
        intro c _
        have hne : (b : ℕ) ≠ 0 := fun h => hbz (Fin.ext h)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ z0)).elim
    · intro a _ haz
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro c _
      have hne : (a : ℕ) ≠ 0 := fun h => haz (Fin.ext h)
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ z0)).elim
  rw [trinom_expansion hp u v w]
  conv_lhs => rw [h1]
  simp only [← Finset.sum_sub_distrib, ← sub_mul, ← Fintype.sum_prod_type']
  rfl

/-- Monomial evaluation function `∏ i, (x i) ^ (e i : ℕ)`. -/
def monomEval {p n : ℕ} (e : Fin n → Fin p) (x : Fin n → ZMod p) : ZMod p :=
  ∏ i : Fin n, (x i) ^ (e i : ℕ)

/-- Core polynomial-method slice-rank bound:
`sliceRank (egTensor p n) ≤ 3 * monomialCount p n ((p - 1) * n / 3)`. -/
theorem sliceRank_egTensor_le {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    sliceRank (egTensor p n) ≤ 3 * monomialCount p n ((p - 1) * n / 3) := by
  classical
  let d : ℕ := (p - 1) * n / 3
  let B : Finset (Fin n → Fin p) := boundedExponents p n d
  let Tidx := Fin p × Fin p × Fin p
  let coeffAll : (Fin n → Tidx) → ZMod p :=
    fun e => ∏ i : Fin n, factorCoeff p (e i).1 (e i).2.1 (e i).2.2
  let proj1 : (Fin n → Tidx) → (Fin n → Fin p) := fun e i => (e i).1
  let proj2 : (Fin n → Tidx) → (Fin n → Fin p) := fun e i => (e i).2.1
  let proj3 : (Fin n → Tidx) → (Fin n → Fin p) := fun e i => (e i).2.2
  -- Step 1: Expand egTensor p n as a sum over e : Fin n → Tidx
  have hexpand : ∀ x y z : Fin n → ZMod p,
      egTensor p n x y z =
        ∑ e : Fin n → Tidx,
          coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y * monomEval (proj3 e) z := by
    intro x y z
    unfold egTensor
    simp_rw [factor_expansion hp]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold coeffAll monomEval proj1 proj2 proj3
    simp only [Finset.prod_mul_distrib]
  -- Step 2: Pigeonhole on total degree: any nonzero term has proj1 e ∈ B ∨ proj2 e ∈ B ∨ proj3 e ∈ B
  have hpigeon : ∀ e : Fin n → Tidx, coeffAll e ≠ 0 →
      proj1 e ∈ B ∨ proj2 e ∈ B ∨ proj3 e ∈ B := by
    intro e hne
    have hcoord : ∀ i : Fin n,
        ((e i).1 : ℕ) + ((e i).2.1 : ℕ) + ((e i).2.2 : ℕ) ≤ p - 1 := by
      intro i
      apply factorCoeff_support
      intro hzero
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    have hsum :
        (∑ i : Fin n, ((e i).1 : ℕ)) +
        (∑ i : Fin n, ((e i).2.1 : ℕ)) +
        (∑ i : Fin n, ((e i).2.2 : ℕ)) ≤ (p - 1) * n := by
      calc (∑ i : Fin n, ((e i).1 : ℕ)) +
            (∑ i : Fin n, ((e i).2.1 : ℕ)) +
            (∑ i : Fin n, ((e i).2.2 : ℕ))
          = ∑ i : Fin n, (((e i).1 : ℕ) + ((e i).2.1 : ℕ) + ((e i).2.2 : ℕ)) := by
              simp only [Finset.sum_add_distrib]
        _ ≤ ∑ _i : Fin n, (p - 1) := Finset.sum_le_sum fun i _ => hcoord i
        _ = (p - 1) * n := by simp [mul_comm]
    by_contra hnone
    push Not at hnone
    simp only [B, boundedExponents, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      proj1, proj2, proj3] at hnone
    rcases hnone with ⟨h1, h2, h3⟩
    -- Since d = (p - 1) * n / 3, having all three strictly > d makes sum ≥ 3*d + 3 > (p - 1) * n
    omega
  -- Step 3: Partition Finset.univ : Finset (Fin n → Tidx) into E₁, E₂, E₃, E₀
  let E₁ : Finset (Fin n → Tidx) := Finset.univ.filter (fun e => proj1 e ∈ B)
  let E₂ : Finset (Fin n → Tidx) := Finset.univ.filter (fun e => proj1 e ∉ B ∧ proj2 e ∈ B)
  let E₃ : Finset (Fin n → Tidx) :=
    Finset.univ.filter (fun e => proj1 e ∉ B ∧ proj2 e ∉ B ∧ proj3 e ∈ B)
  let E₀ : Finset (Fin n → Tidx) :=
    Finset.univ.filter (fun e => proj1 e ∉ B ∧ proj2 e ∉ B ∧ proj3 e ∉ B)
  have hdisj12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1
  have hdisj12_3 : Disjoint (E₁ ∪ E₂) E₃ := by
    rw [Finset.disjoint_left]; intro e h12 h3
    simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with h1 | ⟨_, h2⟩
    · exact h3.1 h1
    · exact h3.2.1 h2
  have hdisj123_0 : Disjoint ((E₁ ∪ E₂) ∪ E₃) E₀ := by
    rw [Finset.disjoint_left]; intro e h123 h0
    simp only [E₁, E₂, E₃, E₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h123 h0
    rcases h123 with (h1 | ⟨_, h2⟩) | ⟨_, _, h3⟩
    · exact h0.1 h1
    · exact h0.2.1 h2
    · exact h0.2.2 h3
  have hunion : ((E₁ ∪ E₂) ∪ E₃) ∪ E₀ = Finset.univ := by
    ext e
    simp only [E₁, E₂, E₃, E₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : proj1 e ∈ B
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : proj2 e ∈ B
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
      · by_cases h3 : proj3 e ∈ B
        · exact Or.inl (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr ⟨h1, h2, h3⟩
  -- Step 4: Construct HasSliceDecomp (egTensor p n) B.card B.card B.card
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let f₁ : Fin B.card → (Fin n → ZMod p) → ZMod p := fun i x => monomEval (eB i).1 x
  let g₁ : Fin B.card → (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun i y z =>
    ∑ e ∈ E₁.filter (fun e => proj1 e = (eB i).1),
      coeffAll e * monomEval (proj2 e) y * monomEval (proj3 e) z
  let f₂ : Fin B.card → (Fin n → ZMod p) → ZMod p := fun j y => monomEval (eB j).1 y
  let g₂ : Fin B.card → (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun j x z =>
    ∑ e ∈ E₂.filter (fun e => proj2 e = (eB j).1),
      coeffAll e * monomEval (proj1 e) x * monomEval (proj3 e) z
  let f₃ : Fin B.card → (Fin n → ZMod p) → ZMod p := fun k z => monomEval (eB k).1 z
  let g₃ : Fin B.card → (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun k x y =>
    ∑ e ∈ E₃.filter (fun e => proj3 e = (eB k).1),
      coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y
  have hdecomp : HasSliceDecomp (egTensor p n) B.card B.card B.card := by
    refine ⟨f₁, g₁, f₂, g₂, f₃, g₃, ?_⟩
    intro x y z
    rw [hexpand x y z, ← hunion, Finset.sum_union hdisj123_0,
      Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have hE0 : ∑ e ∈ E₀, coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y *
        monomEval (proj3 e) z = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hc0 : coeffAll e = 0 := by
        by_contra hne
        rcases hpigeon e hne with h1 | h2 | h3
        · exact he.1 h1
        · exact he.2.1 h2
        · exact he.2.2 h3
      simp [hc0]
    rw [hE0, add_zero]
    have hsum1 : ∑ e ∈ E₁, coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y *
        monomEval (proj3 e) z = ∑ i : Fin B.card, f₁ i x * g₁ i y z := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj1) (t := B)
        (fun e he => by simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f₁, g₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter] at he
      rw [he.2]; ring
    have hsum2 : ∑ e ∈ E₂, coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y *
        monomEval (proj3 e) z = ∑ j : Fin B.card, f₂ j y * g₂ j x z := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj2) (t := B)
        (fun e he => by simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he.2)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f₂, g₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter] at he
      rw [he.2]; ring
    have hsum3 : ∑ e ∈ E₃, coeffAll e * monomEval (proj1 e) x * monomEval (proj2 e) y *
        monomEval (proj3 e) z = ∑ k : Fin B.card, f₃ k z * g₃ k x y := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj3) (t := B)
        (fun e he => by simp only [E₃, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he.2.2)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f₃, g₃]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter] at he
      rw [he.2]; ring
    rw [hsum1, hsum2, hsum3]
  have hle := sliceRank_le_of_hasSliceDecomp hdecomp
  change sliceRank (egTensor p n) ≤ 3 * B.card
  omega

/-- **Ellenberg–Gijswijt / Tao Slice-Rank Upper Bound**:
For every odd prime `p` (`hp : 3 ≤ p`), every dimension `n : ℕ`, and every 3-AP-free subset
`A : Finset (Fin n → ZMod p)`,
`A.card ≤ 3 * monomialCount p n ((p - 1) * n / 3)`. -/
theorem card_le_three_mul_monomialCount {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (A : Finset (Fin n → ZMod p)) (hA : IsThreeAPFree A) :
    A.card ≤ 3 * monomialCount p n ((p - 1) * n / 3) := by
  let ind : (Fin n → ZMod p) → ZMod p := fun x => if x ∈ A then 1 else 0
  have hdiag : (fun x y z => ind x * ind y * ind z * egTensor p n x y z) =
      diagTensor A (fun _ => (1 : ZMod p)) := by
    ext x y z
    rw [egTensor_eq_indicator hp x y z]
    unfold diagTensor ind
    by_cases h : x = y ∧ y = z ∧ x ∈ A
    · rcases h with ⟨rfl, rfl, hx⟩
      have hap : x + x = 2 • x := (two_smul ℕ x).symm
      simp only [hx, hap, and_self, ↓reduceIte, one_mul]
    · have hrhs : (if x = y ∧ y = z ∧ x ∈ A then (1 : ZMod p) else 0) = 0 := by
        simp only [h, ↓reduceIte]
      rw [hrhs]
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · by_cases hz : z ∈ A
          · have hnap : x + z ≠ 2 • y := by
              intro hap
              have ⟨hxy, hyz⟩ := hA x hx y hy z hz hap
              exact h ⟨hxy, hyz, hx⟩
            simp only [hx, hy, hz, hnap, ↓reduceIte, one_mul]
          · simp only [hz, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hy, ↓reduceIte, mul_zero, zero_mul]
      · simp only [hx, ↓reduceIte, zero_mul]
  have hone_ne : ∀ a ∈ A, (1 : ZMod p) ≠ 0 := fun _ _ => one_ne_zero
  calc A.card
      = sliceRank (diagTensor A (fun _ => (1 : ZMod p))) :=
          (sliceRank_diag_eq_card A (fun _ => (1 : ZMod p)) hone_ne).symm
    _ = sliceRank (fun x y z => ind x * ind y * ind z * egTensor p n x y z) := by
          rw [hdiag]
    _ ≤ sliceRank (egTensor p n) :=
          sliceRank_mul_indicators_le ind ind ind (hasFiniteSliceRank_of_fintype_left (egTensor p n))
    _ ≤ 3 * monomialCount p n ((p - 1) * n / 3) :=
          sliceRank_egTensor_le hp

/-- Corollary for Mathlib's verbatim `ThreeAPFree` predicate on `Fin n → ZMod p`. -/
theorem card_le_three_mul_monomialCount_of_threeAPFree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (A : Finset (Fin n → ZMod p)) (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    A.card ≤ 3 * monomialCount p n ((p - 1) * n / 3) :=
  card_le_three_mul_monomialCount hp A ((isThreeAPFree_iff_threeAPFree A).mpr hA)

/-- Corollary for Mathlib's verbatim `addRothNumber` on `(Fin n → ZMod p)`. -/
theorem addRothNumber_univ_le_three_mul_monomialCount {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    addRothNumber (Finset.univ : Finset (Fin n → ZMod p)) ≤
      3 * monomialCount p n ((p - 1) * n / 3) := by
  have hex := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod p))
  rcases hex with ⟨A, _, hAcard, hAfree⟩
  rw [← hAcard]
  exact card_le_three_mul_monomialCount_of_threeAPFree hp A hAfree

/-- Specialized cap-set bound in `(Fin n → ZMod 3)`:
`A.card ≤ 3 * monomialCount 3 n (2 * n / 3)`. -/
theorem capset_card_le_three_mul_monomialCount {n : ℕ}
    (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    A.card ≤ 3 * monomialCount 3 n (2 * n / 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact card_le_three_mul_monomialCount (p := 3) (by decide) A
    ((isCapSet_iff_isThreeAPFree A).mp hA)

end TrinomialAndSliceRankBound

end EllenbergGijswijt
