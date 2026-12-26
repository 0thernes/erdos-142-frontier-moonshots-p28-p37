import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import UnconditionalLasserre.Constants
import UnconditionalLasserre.DominatingLaw
import UnconditionalLasserre.CharacterAndOverlap
import UnconditionalLasserre.LinearIndepToggle
import UnconditionalLasserre.FourierExtraction
import UnconditionalLasserre.MainBarrier

namespace LasserreMaskInstantiation

open scoped BigOperators
open UnconditionalLasserre

/-!
# Exact Rationality of Overlap Panel Errors and Fourier-Parseval Energies

For any active rational test vector `aQ : Finset (Fin n → ZMod q) → ℚ`, this module proves:
1. `expectAll_prod_fProfile_rat`: `expectAll r (∏ i : α, fProfile r t ζ ω (u i))` is an exact rational
   for any finite family `u : α → (Fin n → ZMod q)` (allowing repeated vertices).
2. `panelTerm_rat`: Every overlap-size crossing panel error `panelTerm V a r s m l` is an exact rational.
3. `parsevalEnergy_rat`: Every kernel-averaged Fourier-Parseval energy `parsevalEnergy V a hsk spec`
   is an exact rational.
4. `panel_genuine_energies`: For each panel `(s, m, l)`, the normalized weighted-average Fourier-Parseval
   energies `(A_rat, B_rat)` and negative crossing error `e_rat = -panelTerm_rat` are exact rationals
   satisfying the `LasserreMask.Expansion` inequalities over `ℚ`:
   - `0 ≤ A_rat ∧ 0 ≤ B_rat`
   - `d^s * A_rat ≤ Q_rat ∧ d^(s+1) * B_rat ≤ Q_rat`
   - `e_rat^2 ≤ (panelCost r)^2 * A_rat * B_rat * d^(2*s)`
   where `d = 4 * (C_const r)^2` and `Q_rat` is the unmasked reference quadratic form!
-/

section Rationality

variable {q n : ℕ}

/-- Generalization of `expectAll_prod_uProfile_rat` to any finite index type `α` (allowing
    repeated vertices in the product of `fProfile` evaluations). -/
lemma expectAll_prod_fProfile_rat [Fact q.Prime] (r : ℕ)
    {α : Type*} [Fintype α] (u : α → (Fin n → ZMod q)) :
    ∃ yQ : ℚ, expectAll r (fun t ζ ω => ∏ i : α, fProfile r t ζ ω (u i)) = (yQ : ℝ) := by
  classical
  let termC (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q)
      (ch : InitSlot r) : ℂ :=
    match ch with
    | none => 1
    | some (false, j) => (eps_rat r : ℂ) * zeta4 (ζ j) * charG (ω j) v
    | some (true, j) => (eps_rat r : ℂ) * star (zeta4 (ζ j)) * charG (-ω j) v
  have hg_sum : ∀ ζ ω v, (gProfile r ζ ω v : ℂ) = ∑ ch : InitSlot r, termC ζ ω v ch :=
    fun ζ ω v => gProfile_eq_sum_initSlot r ζ ω v
  have hphi_rat : ∀ φ : α → InitSlot r,
      ∃ qval : ℚ,
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) = (qval : ℂ) := by
    intro φ
    let epsC (ch : InitSlot r) : ℚ := match ch with | none => 1 | some _ => eps_rat r
    let posCnt (j : Fin r) : ℕ := (Finset.univ.filter (fun i : α => φ i = some (false, j))).card
    let negCnt (j : Fin r) : ℕ := (Finset.univ.filter (fun i : α => φ i = some (true, j))).card
    let uVec (j : Fin r) : Fin n → ZMod q :=
      ∑ i : α,
        match φ i with
        | some (false, k) => if k = j then u i else 0
        | some (true, k) => if k = j then -(u i) else 0
        | none => 0
    have hprod_split : ∀ ζ ω,
        ∏ i : α, termC ζ ω (u i) (φ i) =
        ((∏ i : α, epsC (φ i) : ℚ) : ℂ) *
          (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
          charProd uVec ω := by
      intro ζ ω
      have hterm_split : ∀ i : α,
          termC ζ ω (u i) (φ i) =
          (epsC (φ i) : ℂ) *
            (∏ j : Fin r,
              match φ i with
              | some (false, k) => if k = j then zeta4 (ζ j) else 1
              | some (true, k) => if k = j then star (zeta4 (ζ j)) else 1
              | none => 1) *
            (∏ j : Fin r,
              charG (ω j) (match φ i with
                | some (false, k) => if k = j then u i else 0
                | some (true, k) => if k = j then -(u i) else 0
                | none => 0)) := by
        intro i
        cases h : φ i with
        | none => simp [termC, epsC, charG_zero_right]
        | some p =>
          rcases p with ⟨sgn, k⟩
          cases sgn with
          | false =>
            have hp1 : ∏ j : Fin r, (if k = j then zeta4 (ζ j) else (1 : ℂ)) = zeta4 (ζ k) := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hp2 : ∏ j : Fin r, charG (ω j) (if k = j then u i else 0) = charG (ω k) (u i) := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk, charG_zero_right]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            simp only [termC, epsC, hp1, hp2]
          | true =>
            have hp1 : ∏ j : Fin r, (if k = j then star (zeta4 (ζ j)) else (1 : ℂ)) = star (zeta4 (ζ k)) := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hp2 : ∏ j : Fin r, charG (ω j) (if k = j then -(u i) else 0) = charG (-ω k) (u i) := by
              rw [Finset.prod_eq_single k]
              · simp [charG_neg_left, charG_neg_right]
              · intro j _ hjk; simp [Ne.symm hjk, charG_zero_right]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            simp only [termC, epsC, hp1, hp2]
      simp_rw [hterm_split, Finset.prod_mul_distrib, Rat.cast_prod]
      congr 1
      · congr 1
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hsplit_j : ∀ i : α,
            (match φ i with
              | some (false, k) => if k = j then zeta4 (ζ j) else (1 : ℂ)
              | some (true, k) => if k = j then star (zeta4 (ζ j)) else 1
              | none => 1) =
            (if φ i = some (false, j) then zeta4 (ζ j) else 1) *
            (if φ i = some (true, j) then star (zeta4 (ζ j)) else 1) := by
          intro i
          cases h : φ i with
          | none => simp
          | some p =>
            rcases p with ⟨sgn, k⟩
            cases sgn <;> by_cases hkj : k = j <;> simp [hkj]
        simp_rw [hsplit_j, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
                 Finset.prod_const]
        rfl
      · unfold charProd uVec
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl (fun j _ => (charG_sum_right _ _ _).symm)
    simp_rw [hprod_split]
    rcases domLaw_charProd_rat (q := q) (n := n) (r := r) uVec with ⟨qω, hqω⟩
    let qζ : ℚ := ∏ j : Fin r, if (posCnt j + 3 * negCnt j) % 4 = 0 then (1 : ℚ) else 0
    refine ⟨(∏ i : α, epsC (φ i)) * qζ * qω, ?_⟩
    have hpull :
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) *
                (((∏ i : α, epsC (φ i) : ℚ) : ℂ) *
                  (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
                  charProd uVec ω) =
        ((∏ i : α, epsC (φ i) : ℚ) : ℂ) *
          ((4 ^ r : ℂ)⁻¹ * ∑ ζ : Fin r → Fin 4,
            ∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
          (∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) * charProd uVec ω) := by
      have h1 : ∀ (ζ : Fin r → Fin 4),
          ∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) *
              (((∏ i : α, epsC (φ i) : ℚ) : ℂ) *
                (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
                charProd uVec ω) =
          ((∏ i : α, epsC (φ i) : ℚ) : ℂ) *
            (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
            (∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * charProd uVec ω) := fun ζ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ω _ => by ring)
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hpull, hqω]
    have hζ_avg :
        (4 ^ r : ℂ)⁻¹ * ∑ ζ : Fin r → Fin 4,
          ∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j =
        (qζ : ℂ) := by
      rw [(Fintype.prod_sum (fun (j : Fin r) (z : Fin 4) => (zeta4 z) ^ posCnt j * (star (zeta4 z)) ^ negCnt j)).symm]
      have h4 : (4 ^ r : ℂ)⁻¹ = ∏ _j : Fin r, (4 : ℂ)⁻¹ := by simp
      rw [h4, ← Finset.prod_mul_distrib]
      simp_rw [avg_zeta4_pow]
      unfold qζ
      push_cast
      refine Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [hζ_avg]
    push_cast
    rfl
  choose qphi hqphi using hphi_rat
  let qt : ℚ := ((r + 1 : ℚ)⁻¹ * ∑ tIdx : Fin (r + 1), (gridT r tIdx) ^ Fintype.card α)
  refine ⟨qt * ∑ φ : α → InitSlot r, qphi φ, ?_⟩
  apply Complex.ofReal_injective
  unfold expectAll fProfile
  push_cast
  have hprod_t : ∀ tIdx ζ ω,
      ∏ i : α, ((gridT r tIdx : ℂ) * (gProfile r ζ ω (u i) : ℂ)) =
      ((gridT r tIdx : ℂ) ^ Fintype.card α) *
        ∑ φ : α → InitSlot r, ∏ i : α, termC ζ ω (u i) (φ i) := by
    intro tIdx ζ ω
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hg_sum]
    congr 1
    exact Fintype.prod_sum (fun (i : α) (ch : InitSlot r) => termC ζ ω (u i) ch)
  simp_rw [hprod_t]
  have hstep :
      (((r : ℂ) + 1)⁻¹ * (4 ^ r : ℂ)⁻¹) *
        ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((gridT r tIdx : ℂ) ^ Fintype.card α) *
              ∑ φ : α → InitSlot r, ∏ i : α, termC ζ ω (u i) (φ i)) =
      (((r : ℂ) + 1)⁻¹ * ∑ tIdx : Fin (r + 1), (gridT r tIdx : ℂ) ^ Fintype.card α) *
        ∑ φ : α → InitSlot r,
          ((4 ^ r : ℂ)⁻¹ *
            ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i)) := by
    have hinner : ∀ tIdx : Fin (r + 1),
        ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((gridT r tIdx : ℂ) ^ Fintype.card α) *
              ∑ φ : α → InitSlot r, ∏ i : α, termC ζ ω (u i) (φ i)) =
        ((gridT r tIdx : ℂ) ^ Fintype.card α) *
          ∑ φ : α → InitSlot r,
            ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) := by
      intro tIdx
      have h1 : ∀ ζ ω,
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((gridT r tIdx : ℂ) ^ Fintype.card α) *
              ∑ φ : α → InitSlot r, ∏ i : α, termC ζ ω (u i) (φ i)) =
          ((gridT r tIdx : ℂ) ^ Fintype.card α) *
            ∑ φ : α → InitSlot r,
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) := fun ζ ω => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => by ring)
      simp_rw [h1]
      have hpull_t :
          ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
            ((gridT r tIdx : ℂ) ^ Fintype.card α) *
              ∑ φ : α → InitSlot r, (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) =
          ((gridT r tIdx : ℂ) ^ Fintype.card α) *
            ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              ∑ φ : α → InitSlot r, (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
      rw [hpull_t]
      congr 1
      calc ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              ∑ φ : α → InitSlot r, (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i)
          = ∑ ζ : Fin r → Fin 4, ∑ φ : α → InitSlot r, ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    calc (((r : ℂ) + 1)⁻¹ * (4 ^ r : ℂ)⁻¹) *
            ((∑ tIdx : Fin (r + 1), (gridT r tIdx : ℂ) ^ Fintype.card α) *
              ∑ φ : α → InitSlot r, ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i))
        = (((r : ℂ) + 1)⁻¹ * ∑ tIdx : Fin (r + 1), (gridT r tIdx : ℂ) ^ Fintype.card α) *
            ((4 ^ r : ℂ)⁻¹ *
              ∑ φ : α → InitSlot r, ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ i : α, termC ζ ω (u i) (φ i)) := by ring
      _ = _ := by congr 1; rw [Finset.mul_sum]
  rw [hstep]
  simp_rw [hqphi]
  unfold qt
  push_cast
  rfl

/-- Exact overlap-panel crossing error contribution for `(s, m, l)`. -/
noncomputable def panelTerm [NeZero q] (V : Finset (Fin n → ZMod q))
    (a : Finset (Fin n → ZMod q) → ℝ) (r s m l : ℕ) : ℝ := by
  classical
  exact ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
    expectAll r (fun tIdx ζ ω =>
      ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
        if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
          bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
            (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
            (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
            (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
        else 0)

/-- Helper: `expectAll` commutes with finite sums. -/
lemma expectAll_sum [Fact q.Prime] (r : ℕ) {ι : Type*} (S : Finset ι)
    (F : ι → Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ) :
    expectAll r (fun t ζ ω => ∑ i ∈ S, F i t ζ ω) = ∑ i ∈ S, expectAll r (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expectAll_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [expectAll_add, ih]

/-- Rational version of `bTuple` when `a` takes rational values. -/
def bTupleRat {V : Finset (Fin n → ZMod q)} (aQ : Finset (Fin n → ZMod q) → ℚ) (r : ℕ)
    {s m : ℕ} (h : Fin s → V) (x : Fin m → V) : ℚ := by
  classical
  exact if s + m ≤ r ∧ Function.Injective (Fin.append h x) then
    (p_rat r) ^ (s + m) * aQ (tupleSet h ∪ tupleSet x)
  else 0

lemma bTupleRat_cast {V : Finset (Fin n → ZMod q)} (aQ : Finset (Fin n → ZMod q) → ℚ) (r : ℕ)
    {s m : ℕ} (h : Fin s → V) (x : Fin m → V) :
    (bTupleRat aQ r h x : ℝ) = bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x := by
  classical
  unfold bTupleRat bTuple
  split_ifs <;> push_cast <;> rfl

/-- Every overlap-panel error `panelTerm V a r s m l` for a rational vector `aQ` is an exact rational! -/
lemma panelTerm_rat [Fact q.Prime] (V : Finset (Fin n → ZMod q))
    (aQ : Finset (Fin n → ZMod q) → ℚ) (r s m l : ℕ) :
    ∃ eQ : ℚ, panelTerm V (fun S => (aQ S : ℝ)) r s m l = (eQ : ℝ) := by
  classical
  -- For fixed (h, x, y), expand ∏_{i : Fin s} (1 - p * f(h i)) over T ⊆ Fin s.
  have hterm_rat : ∀ (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
      ∃ qv : ℚ,
        expectAll r (fun tIdx ζ ω =>
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x *
              bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0) = (qv : ℝ) := by
    intro h x y
    by_cases h3 : has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y))
    · simp only [h3, ↓reduceIte]
      -- Expand ∏ i : Fin s, f(h i) * (1 - p * f(h i)) using Finset.prod_add
      have hT_rat : ∀ T : Finset (Fin s),
          ∃ qT : ℚ,
            expectAll r (fun tIdx ζ ω =>
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1) *
              (∏ i ∈ T, fProfile r tIdx ζ ω (h i).1) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)) = (qT : ℝ) := by
        intro T
        let u : ((Fin s ⊕ T) ⊕ (Fin m ⊕ Fin l)) → (Fin n → ZMod q) := fun idx =>
          match idx with
          | Sum.inl (Sum.inl i) => (h i).1
          | Sum.inl (Sum.inr i) => (h i.1).1
          | Sum.inr (Sum.inl j) => (x j).1
          | Sum.inr (Sum.inr k) => (y k).1
        rcases expectAll_prod_fProfile_rat (q := q) (n := n) r u with ⟨qT, hqT⟩
        refine ⟨qT, ?_⟩
        rw [← hqT]
        congr 1; funext tIdx ζ ω
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
            Finset.prod_coe_sort T (fun i => fProfile r tIdx ζ ω (h i).1)]
        ring
      choose qT hqT using hT_rat
      let coeff : ℚ := bTupleRat aQ r h x * bTupleRat aQ r h y
      refine ⟨coeff * ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset, (-(p_rat r)) ^ T.card * qT T, ?_⟩
      have hexp_pt : ∀ tIdx ζ ω,
          bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x *
            bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h y *
            (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
            (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
            (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1) =
          (coeff : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset,
              ((-(p_rat r : ℝ)) ^ T.card) *
                ((∏ i : Fin s, fProfile r tIdx ζ ω (h i).1) *
                  (∏ i ∈ T, fProfile r tIdx ζ ω (h i).1) *
                  (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                  (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)) := by
        intro tIdx ζ ω
        have h1sub :
            ∏ i : Fin s, (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) =
            ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset,
              (-(p_rat r : ℝ)) ^ T.card * ∏ i ∈ T, fProfile r tIdx ζ ω (h i).1 := by
          have hrew : ∀ i : Fin s,
              1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1 =
              (-(p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) + 1 := fun _ => by ring
          simp_rw [hrew]
          rw [Finset.prod_add]
          refine Finset.sum_congr rfl (fun T _ => ?_)
          simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
        rw [Finset.prod_mul_distrib, h1sub, Finset.mul_sum]
        have hcoeff_cast : (coeff : ℝ) =
            bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x *
              bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h y := by
          unfold coeff; push_cast; rw [bTupleRat_cast, bTupleRat_cast]
        rw [hcoeff_cast, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T _ => by ring)
      simp_rw [hexp_pt]
      rw [expectAll_const_mul, expectAll_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [expectAll_const_mul, hqT T]
    · refine ⟨0, ?_⟩
      simp only [h3, ↓reduceIte, expectAll_const, Rat.cast_zero]
  choose qhxy hqhxy using hterm_rat
  let pref : ℚ := ((p_rat r) ^ s)⁻¹ / ((s.factorial : ℚ) * (m.factorial : ℚ) * (l.factorial : ℚ))
  refine ⟨pref * ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V, qhxy h x y, ?_⟩
  unfold panelTerm
  rw [expectAll_sum]
  have hswap1 :
      ∑ h : Fin s → V, expectAll r (fun tIdx ζ ω => ∑ x : Fin m → V, ∑ y : Fin l → V,
        if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
          bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x *
            bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h y *
            (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
            (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
            (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
        else 0) =
      ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V, (qhxy h x y : ℝ) := by
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [expectAll_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [expectAll_sum]
    exact Finset.sum_congr rfl (fun y _ => hqhxy h x y)
  rw [hswap1]
  unfold pref
  push_cast
  rfl

/-- Kernel-averaged Fourier-Parseval energy for a given kernel specification `spec : KernelSpec r`. -/
noncomputable def parsevalEnergy [NeZero q] (V : Finset (Fin n → ZMod q))
    (a : Finset (Fin n → ZMod q) → ℝ) {r s k : ℕ} (hsk : s + k ≤ r)
    (spec : KernelSpec r) : ℝ :=
  ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
      ∑ η : Fin (2 * r) → (Fin n → ZMod q),
        ∑ h : Fin s → V, ‖Tsum (V := V) (m := k) a r (by omega) h (evalKernel spec ω η)‖ ^ 2)

lemma parsevalEnergy_nonneg [Fact q.Prime] (V : Finset (Fin n → ZMod q))
    (a : Finset (Fin n → ZMod q) → ℝ) {r s k : ℕ} (hsk : s + k ≤ r)
    (spec : KernelSpec r) :
    0 ≤ parsevalEnergy V a hsk spec := by
  unfold parsevalEnergy
  refine Finset.sum_nonneg (fun ω _ => mul_nonneg ?_ ?_)
  · exact_mod_cast domLaw_nonneg r ω
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun η _ => Finset.sum_nonneg (fun h _ => sq_nonneg _)))

/-- Every kernel-averaged Fourier-Parseval energy for a rational vector `aQ` is an exact rational! -/
lemma parsevalEnergy_rat [Fact q.Prime] (V : Finset (Fin n → ZMod q))
    (aQ : Finset (Fin n → ZMod q) → ℚ) {r s k : ℕ} (hsk : s + k ≤ r)
    (spec : KernelSpec r) :
    ∃ E : ℚ, parsevalEnergy V (fun S => (aQ S : ℝ)) hsk spec = (E : ℝ) := by
  classical
  -- Difference vector in Fin r → (Fin n → ZMod q) for pairs x, x' : Fin k → V
  let diffVec (x x' : Fin k → V) : Fin r → (Fin n → ZMod q) := fun i =>
    if hi : i.1 < k then (x ⟨i.1, hi⟩).1 - (x' ⟨i.1, hi⟩).1 else 0
  have hnorm_sq_eq : ∀ (h : Fin s → V) (ξ : Fin r → (Fin n → ZMod q)),
      ((‖Tsum (V := V) (m := k) (fun S => (aQ S : ℝ)) r (by omega) h ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : Fin k → V, ∑ x' : Fin k → V,
        ((bTupleRat aQ r h x * bTupleRat aQ r h x' : ℚ) : ℂ) * charProd (diffVec x x') ξ := by
    intro h ξ
    have hmul_conj :
        ((‖Tsum (V := V) (m := k) (fun S => (aQ S : ℝ)) r (by omega) h ξ‖ ^ 2 : ℝ) : ℂ) =
        Tsum (V := V) (m := k) (fun S => (aQ S : ℝ)) r (by omega) h ξ *
          star (Tsum (V := V) (m := k) (fun S => (aQ S : ℝ)) r (by omega) h ξ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul_conj]
    unfold Tsum
    rw [Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [map_mul, map_prod, Complex.conj_ofReal]
    simp_rw [← Complex.star_def]
    have hbx : (bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x : ℂ) = (bTupleRat aQ r h x : ℂ) := by
      rw [← bTupleRat_cast]; push_cast; rfl
    have hbx' : (bTuple (fun S => (aQ S : ℝ)) (p_rat r : ℝ) r h x' : ℂ) = (bTupleRat aQ r h x' : ℂ) := by
      rw [← bTupleRat_cast]; push_cast; rfl
    have hprod_eq :
        (∏ j : Fin k, charG (ξ ⟨j.1, by omega⟩) (x j).1) *
          (∏ j : Fin k, star (charG (ξ ⟨j.1, by omega⟩) (x' j).1)) =
        charProd (diffVec x x') ξ := by
      rw [← Finset.prod_mul_distrib]
      unfold charProd diffVec
      have hsplit :
          ∏ i : Fin r, charG (ξ i) (if hi : i.1 < k then (x ⟨i.1, hi⟩).1 - (x' ⟨i.1, hi⟩).1 else 0) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k),
            charG (ξ i) (if hi : i.1 < k then (x ⟨i.1, hi⟩).1 - (x' ⟨i.1, hi⟩).1 else 0) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
        have hnot : ¬ i.1 < k := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        simp [hnot, charG_zero_right]
      rw [hsplit]
      refine Finset.prod_bij (fun (j : Fin k) _ => (⟨j.1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
      · intro i hi
        have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        simp only [j.isLt, ↓reduceDIte, sub_eq_add_neg, charG_add_right, charG_neg_right]
    rw [hbx, hbx']
    push_cast
    calc ((bTupleRat aQ r h x : ℂ) * ∏ j : Fin k, charG (ξ ⟨j.1, by omega⟩) (x j).1) *
            ((bTupleRat aQ r h x' : ℂ) * ∏ j : Fin k, star (charG (ξ ⟨j.1, by omega⟩) (x' j).1))
        = ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
            ((∏ j : Fin k, charG (ξ ⟨j.1, by omega⟩) (x j).1) *
              (∏ j : Fin k, star (charG (ξ ⟨j.1, by omega⟩) (x' j).1))) := by ring
      _ = _ := by rw [hprod_eq]
  -- For each (x, x'), average charProd (diffVec x x') over η then ω against domLaw!
  have hpair_rat : ∀ (x x' : Fin k → V),
      ∃ qv : ℚ,
        ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
            ∑ η : Fin (2 * r) → (Fin n → ZMod q),
              charProd (diffVec x x') (evalKernel spec ω η)) = (qv : ℂ) := by
    intro x x'
    simp_rw [charProd_evalKernel_avg spec (diffVec x x')]
    rcases domLaw_charProd_rat (q := q) (n := n) (r := r) (initAdj spec.1 (diffVec x x')) with ⟨qω, hqω⟩
    let indQ : ℚ := if ∀ e : Fin (2 * r), colAdj (spec.2 e) (diffVec x x') = 0 then 1 else 0
    refine ⟨indQ * qω, ?_⟩
    have hpull :
        ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ((if ∀ e : Fin (2 * r), colAdj (spec.2 e) (diffVec x x') = 0 then (1 : ℂ) else 0) *
            charProd (initAdj spec.1 (diffVec x x')) ω) =
        (indQ : ℂ) *
          ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
            charProd (initAdj spec.1 (diffVec x x')) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      unfold indQ
      split_ifs <;> simp
    rw [hpull, hqω]
    push_cast
    rfl
  choose qxx hqxx using hpair_rat
  refine ⟨∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
      (bTupleRat aQ r h x * bTupleRat aQ r h x') * qxx x x', ?_⟩
  apply Complex.ofReal_injective
  unfold parsevalEnergy
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
             Complex.ofReal_ratCast, Rat.cast_sum, Rat.cast_mul, hnorm_sq_eq]
  -- Swap sums to put (h, x, x') outside (ω, η)
  have hswap_in : ∀ (ω : Fin r → (Fin n → ZMod q)),
      (domLaw r (Fin n → ZMod q) ω : ℂ) *
        ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
              ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                charProd (diffVec x x') (evalKernel spec ω η)) =
      ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
        ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
          ((domLaw r (Fin n → ZMod q) ω : ℂ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                charProd (diffVec x x') (evalKernel spec ω η))) := by
    intro ω
    have hcomm :
        ∑ η : Fin (2 * r) → (Fin n → ZMod q),
          ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
            ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
              charProd (diffVec x x') (evalKernel spec ω η) =
        ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
              charProd (diffVec x x') (evalKernel spec ω η) := by
      calc _ = ∑ h : Fin s → V, ∑ η : Fin (2 * r) → (Fin n → ZMod q),
              ∑ x : Fin k → V, ∑ x' : Fin k → V,
                ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                  charProd (diffVec x x') (evalKernel spec ω η) := Finset.sum_comm
        _ = ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ η : Fin (2 * r) → (Fin n → ZMod q),
              ∑ x' : Fin k → V,
                ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                  charProd (diffVec x x') (evalKernel spec ω η) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    rw [hcomm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [← Finset.mul_sum]
    ring
  simp_rw [hswap_in]
  have hcomm_ω :
      ∑ ω : Fin r → (Fin n → ZMod q),
        ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
          ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
            ((domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  charProd (diffVec x x') (evalKernel spec ω η))) =
      ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
        ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
          (∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  charProd (diffVec x x') (evalKernel spec ω η))) := by
    calc _ = ∑ h : Fin s → V, ∑ ω : Fin r → (Fin n → ZMod q),
            ∑ x : Fin k → V, ∑ x' : Fin k → V,
              ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                ((domLaw r (Fin n → ZMod q) ω : ℂ) *
                  ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                    ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                      charProd (diffVec x x') (evalKernel spec ω η))) := Finset.sum_comm
      _ = ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ ω : Fin r → (Fin n → ZMod q),
            ∑ x' : Fin k → V,
              ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                ((domLaw r (Fin n → ZMod q) ω : ℂ) *
                  ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                    ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                      charProd (diffVec x x') (evalKernel spec ω η))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h : Fin s → V, ∑ x : Fin k → V, ∑ x' : Fin k → V,
            ∑ ω : Fin r → (Fin n → ZMod q),
              ((bTupleRat aQ r h x : ℂ) * (bTupleRat aQ r h x' : ℂ)) *
                ((domLaw r (Fin n → ZMod q) ω : ℂ) *
                  ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                    ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                      charProd (diffVec x x') (evalKernel spec ω η))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)))
  rw [hcomm_ω]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_)))
  rw [hqxx x x']

end Rationality

section GenuinePanelEnergies

variable {q n : ℕ}

/-- Uniform per-panel cost constant: `(r + 1)^3 * panelCost r = C_const r`. -/
def panelCost (r : ℕ) : ℕ :=
  U_const r * 2 ^ (3 * r) * (2 * A_const r) * D_const r

lemma mul_panelCost_eq_C_const (r : ℕ) : (r + 1) ^ 3 * panelCost r = C_const r := by
  unfold panelCost C_const
  ring

private lemma prod_le_prod_real_aux {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hprod_nn (le_trans hfa hga)

private lemma lemma_gain_of_pos_aux [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hsm : s + m ≤ r)
    (spec : KernelSpec r) (e0 : Fin (2 * r)) (j0 : Fin m)
    (hcoeff_ne : (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) ≠ 0)
    (hother_zero : ∀ j : Fin m, j ≠ j0 → colCoeff (spec.2 e0) ⟨j.1, by omega⟩ = 0) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    parsevalEnergy V a hsm spec ≤
      2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact lemma_gain (V := V) a hr hsm spec e0 j0 hcoeff_ne hother_zero

/-- Exact rational equality `Q_real = (Q_rat : ℝ)` for the unmasked reference quadratic form. -/
lemma unmasked_quad_eq_expectAll [Fact q.Prime] (V : Finset (Fin n → ZMod q))
    (r : ℕ) (aQ : Finset (Fin n → ZMod q) → ℚ) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let a : Finset (Fin n → ZMod q) → ℝ := fun S => (aQ S : ℝ)
    ((∑ I ∈ idx, ∑ J ∈ idx, aQ I * aQ J * rawMoment (q := q) (n := n) r (I ∪ J) : ℚ) : ℝ) =
      expectAll r (fun t ζ ω =>
        ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
  intro idx a
  push_cast
  have hterm : ∀ I ∈ idx, ∀ J ∈ idx,
      a I * a J * (rawMoment (q := q) (n := n) r (I ∪ J) : ℝ) =
      expectAll r (fun t ζ ω => a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
    intro I _ J _
    rw [rawMoment_eq, expectAll_const_mul]
  change ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (rawMoment (q := q) (n := n) r (I ∪ J) : ℝ) = _
  rw [Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hterm I hI J hJ))]
  have h1 : ∀ I ∈ idx,
      ∑ J ∈ idx, expectAll r (fun t ζ ω => a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) =
      expectAll r (fun t ζ ω => ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) :=
    fun I _ => (expectAll_sum r idx _).symm
  rw [Finset.sum_congr rfl h1]
  exact (expectAll_sum r idx _).symm

/-- Exact panel decomposition: the difference between the unmasked and masked quadratic forms
    equals the sum of `panelTerm V a r s m l` over all overlap panels `(s, m, l)`. -/
lemma quad_diff_eq_sum_panelTerms [Fact q.Prime] (V : Finset (Fin n → ZMod q))
    {r : ℕ} (hr : 1 ≤ r) (a : Finset (Fin n → ZMod q) → ℝ) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    (∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (rawMoment (q := q) (n := n) r (I ∪ J) : ℝ)) -
    (∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment (q := q) (n := n) r (I ∪ J) : ℝ)) =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s),
            panelTerm V a r s m l := by
  classical
  intro idx
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hQ_exp :
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (rawMoment (q := q) (n := n) r (I ∪ J) : ℝ) =
      expectAll r (fun t ζ ω => ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
    have hterm : ∀ I ∈ idx, ∀ J ∈ idx,
        a I * a J * (rawMoment (q := q) (n := n) r (I ∪ J) : ℝ) =
        expectAll r (fun t ζ ω => a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := fun I _ J _ => by
      rw [rawMoment_eq, expectAll_const_mul]
    rw [Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hterm I hI J hJ))]
    have h1 : ∀ I ∈ idx,
        ∑ J ∈ idx, expectAll r (fun t ζ ω => a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) =
        expectAll r (fun t ζ ω => ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) :=
      fun I _ => (expectAll_sum r idx _).symm
    rw [Finset.sum_congr rfl h1]
    exact (expectAll_sum r idx _).symm
  have hQstar_exp :
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment (q := q) (n := n) r (I ∪ J) : ℝ) =
      expectAll r (fun t ζ ω =>
        ∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
    have hterm : ∀ I ∈ idx, ∀ J ∈ idx,
        a I * a J * (maskedMoment (q := q) (n := n) r (I ∪ J) : ℝ) =
        expectAll r (fun t ζ ω =>
          if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
      intro I _ J _
      by_cases hIJ : has3AP (I ∪ J)
      · simp [hIJ, maskedMoment_zero_of_has3AP r hIJ, expectAll_const]
      · simp only [hIJ, ↓reduceIte, maskedMoment, rawMoment_eq]
        rw [expectAll_const_mul]
    rw [Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hterm I hI J hJ))]
    have h1 : ∀ I ∈ idx,
        ∑ J ∈ idx, expectAll r (fun t ζ ω =>
          if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) =
        expectAll r (fun t ζ ω =>
          ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) :=
      fun I _ => (expectAll_sum r idx _).symm
    rw [Finset.sum_congr rfl h1]
    exact (expectAll_sum r idx _).symm
  rw [hQ_exp, hQstar_exp, ← expectAll_sub]
  have hsub_in : ∀ tIdx ζ ω,
      (∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) -
      (∑ I ∈ idx, ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) =
      ∑ I ∈ idx, ∑ J ∈ idx,
        if has3AP (I ∪ J) then a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0 := by
    intro tIdx ζ ω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)
  simp_rw [hsub_in]
  have htupl : ∀ tIdx ζ ω,
      (∑ I ∈ idx, ∑ J ∈ idx,
        if has3AP (I ∪ J) then a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0) =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s),
            ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                  bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                    (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                    (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                    (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
                else 0 := by
    intro tIdx ζ ω
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      linarith [(fProfile_bounds hr tIdx ζ ω v).1]
    exact masked_tuple_expansion V r hp_ne (fProfile r tIdx ζ ω) hf_ne a (fun I J => has3AP (I ∪ J))
  simp_rw [htupl]
  rw [expectAll_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [expectAll_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [expectAll_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold panelTerm
  exact expectAll_const_mul _ _ _

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Genuine Rational Fourier-Parseval Panel Certificate**:
    For every panel `(s, m, l)` with `s + m ≤ r`, `s + l ≤ r`, and every 3-AP-active rational vector `aQ`,
    produces exact rational energies `A_rat` (from `lemma_extract_kernel`) and `B_rat` (from `lemma_gain`)
    together with the exact negative panel error `e_rat = -panelTerm_rat`, satisfying all five
    `LasserreMask.Expansion` inequalities over `ℚ` with parameter `d = 4 * (C_const r)^2`! -/
theorem panel_genuine_energies [Fact q.Prime] (hq2 : q ≠ 2) {V : Finset (Fin n → ZMod q)}
    {r s m l : ℕ} (hr : 1 ≤ r) (hsm : s + m ≤ r) (hsl : s + l ≤ r)
    (aQ : Finset (Fin n → ZMod q) → ℚ)
    (ha_act : ∀ I, has3AP I → aQ I = 0) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q_rat : ℚ := ∑ I ∈ idx, ∑ J ∈ idx, aQ I * aQ J * rawMoment (q := q) (n := n) r (I ∪ J)
    let d_nat : ℕ := 4 * (C_const r) ^ 2
    ∃ A_rat B_rat e_rat : ℚ,
      (e_rat : ℝ) = -panelTerm V (fun S => (aQ S : ℝ)) r s m l ∧
      0 ≤ A_rat ∧ 0 ≤ B_rat ∧
      (d_nat : ℚ) ^ s * A_rat ≤ Q_rat ∧
      (d_nat : ℚ) ^ (s + 1) * B_rat ≤ Q_rat ∧
      e_rat ^ 2 ≤ (panelCost r : ℚ) ^ 2 * A_rat * B_rat * (d_nat : ℚ) ^ (2 * s) := by
  classical
  intro idx Q_rat d_nat
  let a : Finset (Fin n → ZMod q) → ℝ := fun S => (aQ S : ℝ)
  have ha_act_real : ∀ I, has3AP I → a I = 0 := fun I hI => by simp [a, ha_act I hI]
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by
    unfold d_nat; have := C_const_pos hr; positivity
  have hp_eq_inv_d : (p_rat r : ℝ) = (d_nat : ℝ)⁻¹ := by
    unfold p_rat d_nat; push_cast; rw [one_div]
  have hd_eq_inv_p : (d_nat : ℝ) = (p_rat r : ℝ)⁻¹ := by
    rw [hp_eq_inv_d, inv_inv]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hqge : 2 ≤ q := (Fact.out : q.Prime).two_le
    exact hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hqge)
  set Q := expectAll r (fun t ζ ω =>
    ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
  have hQ_eq_rat : (Q_rat : ℝ) = Q := unmasked_quad_eq_expectAll V r aQ
  have hQ_nonneg : 0 ≤ Q := by
    refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      linarith [(fProfile_bounds hr tIdx ζ ω v).1]
    unfold uProfile
    rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a]
    refine Finset.sum_nonneg (fun H _ => ?_)
    have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
      Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
    positivity
  -- Exact rationality of panelTerm
  rcases panelTerm_rat (q := q) (n := n) V aQ r s m l with ⟨pQ, hpQ⟩
  -- Set up surviving subsets of crossing triples
  let eCT : Fin (Fintype.card (CrossingTriple s m l)) ≃ CrossingTriple s m l :=
    (Fintype.equivFin (CrossingTriple s m l)).symm
  let eSlot : Slot s m l ≃ Fin (s + (m + l)) := slotEquiv s m l
  let vecs : Fin (Fintype.card (CrossingTriple s m l)) → (Fin (s + (m + l)) → ZMod q) :=
    fun idxCT idxS => crossingVec q (eCT idxCT) (eSlot.symm idxS)
  have hvecs_ne : ∀ i, vecs i ≠ 0 := by
    intro i h0
    apply crossingVec_ne_zero (q := q) (eCT i)
    funext p
    have := congrFun h0 (eSlot p)
    simpa [vecs] using this
  let surv := survivingSubsets vecs
  have hsurv_card : (surv.card : ℝ) ≤ (U_const r : ℝ) := by
    have h1 : surv.card ≤ (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l)) :=
      card_survivingSubsets_le vecs
    have h2 : Fintype.card (CrossingTriple s m l) ≤ B_const r :=
      card_CrossingTriple_le hsm hsl
    have h3 : (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l)) ≤ (B_const r + 1) ^ (2 * r) := by
      calc (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l))
          ≤ (B_const r + 1) ^ (s + (m + l)) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (B_const r + 1) ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans h3
  -- Uniform rational L1 weights for InitSlot choices (independent of tIdx and ζ)
  let epsC (ch : InitSlot r) : ℚ := match ch with | none => 1 | some _ => eps_rat r
  have hepsC_nn : ∀ ch : InitSlot r, (0 : ℚ) ≤ epsC ch := fun ch => by
    cases ch with
    | none => simp [epsC]
    | some _ => exact le_of_lt (eps_rat_pos hr)
  have hepsC_sum : ∑ ch : InitSlot r, (epsC ch : ℝ) ≤ 2 := by
    unfold InitSlot
    rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [epsC, Rat.cast_one]
    have hsum1 : ∑ _a : Fin r, (eps_rat r : ℝ) = 1 / 8 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, eps_rat]
      push_cast
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hrne]
    rw [hsum1]
    norm_num
  let wPhi (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r) : ℚ :=
    (∏ j : Fin m, epsC (φx j)) * (∏ k : Fin l, epsC (φy k))
  have hwPhi_nn : ∀ φx φy, (0 : ℝ) ≤ (wPhi φx φy : ℝ) := fun φx φy => by
    unfold wPhi
    push_cast
    exact mul_nonneg (Finset.prod_nonneg (fun j _ => by exact_mod_cast hepsC_nn (φx j)))
      (Finset.prod_nonneg (fun k _ => by exact_mod_cast hepsC_nn (φy k)))
  have hwPhi_sum_le :
      ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, (wPhi φx φy : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    have hfac :
        ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, (wPhi φx φy : ℝ) =
        (∑ φx : Fin m → InitSlot r, ∏ j : Fin m, (epsC (φx j) : ℝ)) *
        (∑ φy : Fin l → InitSlot r, ∏ k : Fin l, (epsC (φy k) : ℝ)) := by
      unfold wPhi
      simp_rw [Rat.cast_mul, Rat.cast_prod, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac,
        (Fintype.prod_sum (fun (_ : Fin m) (ch : InitSlot r) => (epsC ch : ℝ))).symm,
        (Fintype.prod_sum (fun (_ : Fin l) (ch : InitSlot r) => (epsC ch : ℝ))).symm]
    have h1 : ∏ _j : Fin m, ∑ ch : InitSlot r, (epsC ch : ℝ) ≤ (2 : ℝ) ^ m := by
      calc _ ≤ ∏ _j : Fin m, (2 : ℝ) :=
            prod_le_prod_real_aux _ _ _ (fun _ _ => Finset.sum_nonneg (fun ch _ => by exact_mod_cast hepsC_nn ch)) (fun _ _ => hepsC_sum)
        _ = (2 : ℝ) ^ m := by simp
    have h2 : ∏ _k : Fin l, ∑ ch : InitSlot r, (epsC ch : ℝ) ≤ (2 : ℝ) ^ l := by
      calc _ ≤ ∏ _k : Fin l, (2 : ℝ) :=
            prod_le_prod_real_aux _ _ _ (fun _ _ => Finset.sum_nonneg (fun ch _ => by exact_mod_cast hepsC_nn ch)) (fun _ _ => hepsC_sum)
        _ = (2 : ℝ) ^ l := by simp
    calc _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ l :=
          mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun ch _ => by exact_mod_cast hepsC_nn ch))) (by positivity)
      _ = (2 : ℝ) ^ (m + l) := (pow_add 2 m l).symm
      _ ≤ (2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- For each S ∈ surv, enumerate S into Fin (2*r) → Option (CrossingTriple s m l)
  let enumS (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) : Fin (2 * r) → Option (CrossingTriple s m l) :=
    fun e => (S.toList[e.1]?).map eCT
  let makeSpecX (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) (φx : Fin m → InitSlot r) : KernelSpec r :=
    (fun i => if hi : i.1 < m then φx ⟨i.1, hi⟩ else none,
     fun e => match enumS S e with | none => (none, none, none) | some t => projXCol (by omega) t)
  let makeSpecY (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) (φy : Fin l → InitSlot r) : KernelSpec r :=
    (fun i => if hi : i.1 < l then φy ⟨i.1, hi⟩ else none,
     fun e => match enumS S e with | none => (none, none, none) | some t => projYCol (by omega) t)
  -- Exact rational Parseval energies for makeSpecX and makeSpecY
  choose EX_rat hEX_rat using fun S φx => parsevalEnergy_rat (q := q) (n := n) V aQ hsm (makeSpecX S φx)
  choose EY_rat hEY_rat using fun S φy => parsevalEnergy_rat (q := q) (n := n) V aQ hsl (makeSpecY S φy)
  -- Decide for each S ∈ surv whether t0 = enumS S 0 has its singleton slot on the X-side
  let xIsGain (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) : Prop :=
    match enumS S ⟨0, by omega⟩ with
    | none => False
    | some t0 =>
      ∃ j0 : Fin m,
        (∀ j : Fin m, j ≠ j0 →
          t0.1.1 ≠ Sum.inr (Sum.inl j) ∧ t0.1.2.1 ≠ Sum.inr (Sum.inl j) ∧ t0.1.2.2 ≠ Sum.inr (Sum.inl j)) ∧
        (t0.1.1 = Sum.inr (Sum.inl j0) ∨ t0.1.2.1 = Sum.inr (Sum.inl j0) ∨ t0.1.2.2 = Sum.inr (Sum.inl j0))
  let E_base_rat (S : Finset (Fin (Fintype.card (CrossingTriple s m l))))
      (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r) : ℚ :=
    @ite ℚ (xIsGain S) (Classical.propDecidable _) (EY_rat S φy) (EX_rat S φx)
  let E_gain_rat (S : Finset (Fin (Fintype.card (CrossingTriple s m l))))
      (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r) : ℚ :=
    @ite ℚ (xIsGain S) (Classical.propDecidable _) (EX_rat S φx) (EY_rat S φy)
  -- Verify nonnegativity, upper bounds, and inner Cauchy-Schwarz bound for every S ∈ surv!
  have hE_props : ∀ S ∈ surv, ∀ (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r),
      0 ≤ (E_base_rat S φx φy : ℝ) ∧
      0 ≤ (E_gain_rat S φx φy : ℝ) ∧
      (E_base_rat S φx φy : ℝ) ≤ 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q ∧
      (E_gain_rat S φx φy : ℝ) ≤ 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q ∧
      (E_base_rat S φx φy : ℝ) * (E_gain_rat S φx φy : ℝ) =
        parsevalEnergy V a hsm (makeSpecX S φx) * parsevalEnergy V a hsl (makeSpecY S φy) := by
    intro S hS φx φy
    have hScard := card_le_of_mem_surviving vecs hS
    have hSpos : 1 ≤ S.card := hScard.1
    have hlen : 0 < S.toList.length := by rw [Finset.length_toList]; omega
    let t0 : CrossingTriple s m l := eCT (S.toList[0]'hlen)
    have ht0 : enumS S ⟨0, by omega⟩ = some t0 := by
      simp [enumS, t0, List.getElem?_eq_getElem hlen]
    have hEX_nn : 0 ≤ parsevalEnergy V a hsm (makeSpecX S φx) := parsevalEnergy_nonneg V a hsm _
    have hEY_nn : 0 ≤ parsevalEnergy V a hsl (makeSpecY S φy) := parsevalEnergy_nonneg V a hsl _
    have hX_ext : parsevalEnergy V a hsm (makeSpecX S φx) ≤
        2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q :=
      lemma_extract_kernel (V := V) a hr hsm (makeSpecX S φx)
    have hY_ext : parsevalEnergy V a hsl (makeSpecY S φy) ≤
        2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q :=
      lemma_extract_kernel (V := V) a hr hsl (makeSpecY S φy)
    rcases Classical.em (xIsGain S) with hxg | hxg
    · -- X-side has singleton slot j0
      have hx_ex : ∃ j0 : Fin m,
          (∀ j : Fin m, j ≠ j0 →
            t0.1.1 ≠ Sum.inr (Sum.inl j) ∧ t0.1.2.1 ≠ Sum.inr (Sum.inl j) ∧ t0.1.2.2 ≠ Sum.inr (Sum.inl j)) ∧
          (t0.1.1 = Sum.inr (Sum.inl j0) ∨ t0.1.2.1 = Sum.inr (Sum.inl j0) ∨ t0.1.2.2 = Sum.inr (Sum.inl j0)) := by
        unfold xIsGain at hxg; rwa [ht0] at hxg
      rcases hx_ex with ⟨j0, hj0_other, hj0_hit⟩
      have hm_pos : 1 ≤ m := by have := j0.isLt; omega
      have hX_gain : parsevalEnergy V a hsm (makeSpecX S φx) ≤
          2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
        refine lemma_gain_of_pos_aux (V := V) a hr hm_pos hsm (makeSpecX S φx) ⟨0, by omega⟩ j0 ?_ ?_
        · simp only [makeSpecX, ht0]
          rw [colCoeff_projXCol]
          unfold crossingVec
          rcases hj0_hit with h1 | h2 | h3
          · have h12 : t0.1.1 ≠ t0.1.2.1 := t0.2.1
            have h13 : t0.1.1 ≠ t0.1.2.2 := t0.2.2.1
            rw [← h1]; simp [h12, h13]
          · have h21 : t0.1.2.1 ≠ t0.1.1 := t0.2.1.symm
            have h23 : t0.1.2.1 ≠ t0.1.2.2 := t0.2.2.2.1
            rw [← h2]; simp [h21, h23, h2ne]
          · have h31 : t0.1.2.2 ≠ t0.1.1 := t0.2.2.1.symm
            have h32 : t0.1.2.2 ≠ t0.1.2.1 := t0.2.2.2.1.symm
            rw [← h3]; simp [h31, h32]
        · intro j hjne
          simp only [makeSpecX, ht0]
          have hno := hj0_other j hjne
          unfold colCoeff projXCol; dsimp only
          have hn1 : slotToXOpt (by omega : m ≤ r) t0.1.1 ≠ some ⟨j.1, by omega⟩ := by
            cases hp1 : t0.1.1 with
            | inl _ => simp [slotToXOpt]
            | inr p' => cases p' with
              | inl j' =>
                simp only [slotToXOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.1; rw [hp1]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              | inr _ => simp [slotToXOpt]
          have hn2 : slotToXOpt (by omega : m ≤ r) t0.1.2.1 ≠ some ⟨j.1, by omega⟩ := by
            cases hp2 : t0.1.2.1 with
            | inl _ => simp [slotToXOpt]
            | inr p' => cases p' with
              | inl j' =>
                simp only [slotToXOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.2.1; rw [hp2]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              | inr _ => simp [slotToXOpt]
          have hn3 : slotToXOpt (by omega : m ≤ r) t0.1.2.2 ≠ some ⟨j.1, by omega⟩ := by
            cases hp3 : t0.1.2.2 with
            | inl _ => simp [slotToXOpt]
            | inr p' => cases p' with
              | inl j' =>
                simp only [slotToXOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.2.2; rw [hp3]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              | inr _ => simp [slotToXOpt]
          simp only [hn1, hn2, hn3, ↓reduceIte, add_zero, sub_zero]
      simp only [E_base_rat, E_gain_rat, hxg, ↓reduceIte]
      rw [← hEX_rat S φx, ← hEY_rat S φy]
      exact ⟨hEY_nn, hEX_nn, hY_ext, hX_gain, mul_comm _ _⟩
    · -- Y-side must have singleton slot k0 by crossing_has_singleton_side!
      have hy_ex : ∃ k0 : Fin l,
          (∀ k : Fin l, k ≠ k0 →
            t0.1.1 ≠ Sum.inr (Sum.inr k) ∧ t0.1.2.1 ≠ Sum.inr (Sum.inr k) ∧ t0.1.2.2 ≠ Sum.inr (Sum.inr k)) ∧
          (t0.1.1 = Sum.inr (Sum.inr k0) ∨ t0.1.2.1 = Sum.inr (Sum.inr k0) ∨ t0.1.2.2 = Sum.inr (Sum.inr k0)) := by
        rcases crossing_has_singleton_side t0 with hx | hy
        · exfalso; apply hxg; unfold xIsGain; rwa [ht0]
        · exact hy
      rcases hy_ex with ⟨k0, hk0_other, hk0_hit⟩
      have hl_pos : 1 ≤ l := by have := k0.isLt; omega
      have hY_gain : parsevalEnergy V a hsl (makeSpecY S φy) ≤
          2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
        refine lemma_gain_of_pos_aux (V := V) a hr hl_pos hsl (makeSpecY S φy) ⟨0, by omega⟩ k0 ?_ ?_
        · simp only [makeSpecY, ht0]
          rw [colCoeff_projYCol]
          unfold crossingVec
          rcases hk0_hit with h1 | h2 | h3
          · have h12 : t0.1.1 ≠ t0.1.2.1 := t0.2.1
            have h13 : t0.1.1 ≠ t0.1.2.2 := t0.2.2.1
            rw [← h1]; simp [h12, h13]
          · have h21 : t0.1.2.1 ≠ t0.1.1 := t0.2.1.symm
            have h23 : t0.1.2.1 ≠ t0.1.2.2 := t0.2.2.2.1
            rw [← h2]; simp [h21, h23, h2ne]
          · have h31 : t0.1.2.2 ≠ t0.1.1 := t0.2.2.1.symm
            have h32 : t0.1.2.2 ≠ t0.1.2.1 := t0.2.2.2.1.symm
            rw [← h3]; simp [h31, h32]
        · intro k hkne
          simp only [makeSpecY, ht0]
          have hno := hk0_other k hkne
          unfold colCoeff projYCol; dsimp only
          have hn1 : slotToYOpt (by omega : l ≤ r) t0.1.1 ≠ some ⟨k.1, by omega⟩ := by
            cases hp1 : t0.1.1 with
            | inl _ => simp [slotToYOpt]
            | inr p' => cases p' with
              | inl _ => simp [slotToYOpt]
              | inr k' =>
                simp only [slotToYOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.1; rw [hp1]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
          have hn2 : slotToYOpt (by omega : l ≤ r) t0.1.2.1 ≠ some ⟨k.1, by omega⟩ := by
            cases hp2 : t0.1.2.1 with
            | inl _ => simp [slotToYOpt]
            | inr p' => cases p' with
              | inl _ => simp [slotToYOpt]
              | inr k' =>
                simp only [slotToYOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.2.1; rw [hp2]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
          have hn3 : slotToYOpt (by omega : l ≤ r) t0.1.2.2 ≠ some ⟨k.1, by omega⟩ := by
            cases hp3 : t0.1.2.2 with
            | inl _ => simp [slotToYOpt]
            | inr p' => cases p' with
              | inl _ => simp [slotToYOpt]
              | inr k' =>
                simp only [slotToYOpt, ne_eq, Option.some.injEq]
                intro heq; apply hno.2.2; rw [hp3]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
          simp only [hn1, hn2, hn3, ↓reduceIte, add_zero, sub_zero]
      simp only [E_base_rat, E_gain_rat, hxg, ↓reduceIte]
      rw [← hEX_rat S φx, ← hEY_rat S φy]
      exact ⟨hEX_nn, hEY_nn, hX_ext, hY_gain, rfl⟩
  -- Define the exact rational panel energies A_rat and B_rat!
  let K_norm : ℚ := (U_const r : ℚ) * (2 : ℚ) ^ (2 * r) * (2 * (A_const r : ℚ) * (D_const r : ℚ))
  have hK_pos : (0 : ℝ) < (K_norm : ℝ) := by
    unfold K_norm
    have hU := U_const_pos hr
    have hA := A_const_pos hr
    have hD := D_const_pos hr
    push_cast
    positivity
  let sumBase : ℚ := ∑ S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
      wPhi φx φy * E_base_rat S φx φy
  let sumGain : ℚ := ∑ S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
      wPhi φx φy * E_gain_rat S φx φy
  let A_rat : ℚ := sumBase / K_norm
  let B_rat : ℚ := sumGain / K_norm
  -- Check nonnegativity and Q-bounds for A_rat and B_rat
  have hsumBase_nn : (0 : ℝ) ≤ (sumBase : ℝ) := by
    unfold sumBase; push_cast
    exact Finset.sum_nonneg (fun S hS => Finset.sum_nonneg (fun φx _ => Finset.sum_nonneg (fun φy _ =>
      mul_nonneg (hwPhi_nn φx φy) (hE_props S hS φx φy).1)))
  have hsumGain_nn : (0 : ℝ) ≤ (sumGain : ℝ) := by
    unfold sumGain; push_cast
    exact Finset.sum_nonneg (fun S hS => Finset.sum_nonneg (fun φx _ => Finset.sum_nonneg (fun φy _ =>
      mul_nonneg (hwPhi_nn φx φy) (hE_props S hS φx φy).2.1)))
  have hA_nn : 0 ≤ A_rat := by
    have : (0 : ℝ) ≤ (A_rat : ℝ) := by unfold A_rat; push_cast; exact div_nonneg hsumBase_nn (le_of_lt hK_pos)
    exact_mod_cast this
  have hB_nn : 0 ≤ B_rat := by
    have : (0 : ℝ) ≤ (B_rat : ℝ) := by unfold B_rat; push_cast; exact div_nonneg hsumGain_nn (le_of_lt hK_pos)
    exact_mod_cast this
  have hsumBase_le : (sumBase : ℝ) ≤ (K_norm : ℝ) * (p_rat r : ℝ) ^ s * Q := by
    unfold sumBase; push_cast
    have hAD_nn : 0 ≤ 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q := by positivity
    calc ∑ S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) * (E_base_rat S φx φy : ℝ)
        ≤ ∑ _S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) * (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) :=
          Finset.sum_le_sum (fun S hS => Finset.sum_le_sum (fun φx _ => Finset.sum_le_sum (fun φy _ =>
            mul_le_mul_of_nonneg_left (hE_props S hS φx φy).2.2.1 (hwPhi_nn φx φy))))
      _ = (surv.card : ℝ) *
            (∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, (wPhi φx φy : ℝ)) *
            (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) := by
          simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U_const r : ℝ) * (2 : ℝ) ^ (2 * r) *
            (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) := by
          refine mul_le_mul_of_nonneg_right ?_ hAD_nn
          exact mul_le_mul hsurv_card hwPhi_sum_le
            (Finset.sum_nonneg (fun φx _ => Finset.sum_nonneg (fun φy _ => hwPhi_nn φx φy)))
            (Nat.cast_nonneg _)
      _ = (K_norm : ℝ) * (p_rat r : ℝ) ^ s * Q := by unfold K_norm; push_cast; ring
  have hsumGain_le : (sumGain : ℝ) ≤ (K_norm : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
    unfold sumGain; push_cast
    have hAD_nn : 0 ≤ 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by positivity
    calc ∑ S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) * (E_gain_rat S φx φy : ℝ)
        ≤ ∑ _S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) * (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) :=
          Finset.sum_le_sum (fun S hS => Finset.sum_le_sum (fun φx _ => Finset.sum_le_sum (fun φy _ =>
            mul_le_mul_of_nonneg_left (hE_props S hS φx φy).2.2.2.1 (hwPhi_nn φx φy))))
      _ = (surv.card : ℝ) *
            (∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, (wPhi φx φy : ℝ)) *
            (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) := by
          simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U_const r : ℝ) * (2 : ℝ) ^ (2 * r) *
            (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) := by
          refine mul_le_mul_of_nonneg_right ?_ hAD_nn
          exact mul_le_mul hsurv_card hwPhi_sum_le
            (Finset.sum_nonneg (fun φx _ => Finset.sum_nonneg (fun φy _ => hwPhi_nn φx φy)))
            (Nat.cast_nonneg _)
      _ = (K_norm : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by unfold K_norm; push_cast; ring
  have hdA_le : (d_nat : ℚ) ^ s * A_rat ≤ Q_rat := by
    have hR : ((d_nat : ℚ) ^ s * A_rat : ℝ) ≤ (Q_rat : ℝ) := by
      rw [hQ_eq_rat]
      unfold A_rat; push_cast
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      have hmul := mul_le_mul_of_nonneg_left hsumBase_le (pow_nonneg (le_of_lt hd_pos) s)
      refine hmul.trans_eq ?_
      rw [hp_eq_inv_d, inv_pow]
      have hdne : (d_nat : ℝ) ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hd_pos)
      field_simp [hdne]
    exact_mod_cast hR
  have hdB_le : (d_nat : ℚ) ^ (s + 1) * B_rat ≤ Q_rat := by
    have hR : ((d_nat : ℚ) ^ (s + 1) * B_rat : ℝ) ≤ (Q_rat : ℝ) := by
      rw [hQ_eq_rat]
      unfold B_rat; push_cast
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      have hmul := mul_le_mul_of_nonneg_left hsumGain_le (pow_nonneg (le_of_lt hd_pos) (s + 1))
      refine hmul.trans_eq ?_
      rw [hp_eq_inv_d, inv_pow]
      have hdne : (d_nat : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) (ne_of_gt hd_pos)
      field_simp [hdne]
    exact_mod_cast hR
  -- Now prove |panelTerm| ≤ d^s * 2^r * ∑ S, ∑ φx, ∑ φy, wPhi * √(E_base) * √(E_gain)!
  have hS_cs_bound : ∀ (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4)
      (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) (hS : S ∈ surv),
      ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
          (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
          (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
          (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
          (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
            then (1 : ℂ) else 0)‖ ≤
        (2 : ℝ) ^ r *
          ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ) := by
    intro tIdx ζ S hS
    have hScard := card_le_of_mem_surviving vecs hS
    have hSle2r : S.card ≤ 2 * r := by omega
    have hind_char : ∀ (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
        (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
          then (1 : ℂ) else 0) =
        (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ∏ e : Fin (2 * r),
              match enumS S e with
              | none => 1
              | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p) := by
      intro h x y
      let gFun (e : Fin (2 * r)) (ηe : Fin n → ZMod q) : ℂ :=
        match enumS S e with
        | none => 1
        | some t => charG ηe (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)
      change _ = (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ * ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∏ e : Fin (2 * r), gFun e (η e)
      rw [← Fintype.prod_sum gFun]
      have hcard : (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ) =
          ∏ _e : Fin (2 * r), (Fintype.card (Fin n → ZMod q) : ℂ) := by simp [Fintype.card_pi]
      rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      dsimp only [gFun]
      have hfac : ∀ e : Fin (2 * r),
          (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ *
            ∑ ηe : Fin n → ZMod q,
              (match enumS S e with
                | none => (1 : ℂ)
                | some t => charG ηe (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) =
          match enumS S e with
          | none => 1
          | some t => if ∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0 then 1 else 0 := by
        intro e
        cases hopt : enumS S e with
        | none =>
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        | some t => exact avg_charG_eq_ite _
      simp_rw [hfac]
      split_ifs with hall
      · symm
        refine Finset.prod_eq_one (fun e _ => ?_)
        cases hopt : enumS S e with
        | none => rfl
        | some t =>
          unfold enumS at hopt
          rcases Option.map_eq_some_iff.mp hopt with ⟨i, hi_get, rfl⟩
          have hiS : i ∈ S := Finset.mem_toList.mp (List.mem_of_getElem? hi_get)
          simp only [hall i hiS, ↓reduceIte]
      · push Not at hall
        rcases hall with ⟨i, hiS, hne⟩
        have himem : i ∈ S.toList := Finset.mem_toList.mpr hiS
        rcases List.getElem_of_mem himem with ⟨idxL, hidx_lt, hidx_eq⟩
        have hidx_2r : idxL < 2 * r := by
          have : S.toList.length = S.card := Finset.length_toList S
          omega
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨idxL, hidx_2r⟩ : Fin (2 * r))) ?_
        have hget : enumS S ⟨idxL, hidx_2r⟩ = some (eCT i) := by
          simp [enumS, List.getElem?_eq_getElem hidx_lt, hidx_eq]
        rw [hget]
        simp only [hne, ↓reduceIte]
    let fCoef (ch : InitSlot r) : ℂ :=
      match ch with
      | none => (gridT r tIdx : ℂ)
      | some (false, i) => (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * zeta4 (ζ i)
      | some (true, i) => (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * star (zeta4 (ζ i))
    let slotFreq (ch : InitSlot r) (ω : Fin r → (Fin n → ZMod q)) : Fin n → ZMod q :=
      match ch with
      | none => 0
      | some (false, i) => ω i
      | some (true, i) => -ω i
    have hfCoef_le : ∀ ch : InitSlot r, ‖fCoef ch‖ ≤ (epsC ch : ℝ) := by
      have ht_le : ‖(gridT r tIdx : ℂ)‖ ≤ 1 := by
        have hb := gridT_bounds hr tIdx
        have h1 : (0 : ℝ) ≤ (gridT r tIdx : ℝ) := by
          have : (1 / 2 : ℝ) ≤ (gridT r tIdx : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hb.1
          linarith
        have h2 : (gridT r tIdx : ℝ) ≤ 1 := by exact_mod_cast hb.2
        rw [show (gridT r tIdx : ℂ) = ((gridT r tIdx : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
        exact h2
      have heps_norm : ‖(eps_rat r : ℂ)‖ = (eps_rat r : ℝ) := by
        have hpos : (0 : ℝ) < (eps_rat r : ℝ) := by exact_mod_cast eps_rat_pos hr
        rw [show (eps_rat r : ℂ) = ((eps_rat r : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      intro ch
      cases ch with
      | none => simpa [fCoef, epsC] using ht_le
      | some p =>
        rcases p with ⟨sgn, i⟩
        cases sgn with
        | false =>
          simp only [fCoef, epsC, norm_mul, norm_zeta4, mul_one, heps_norm]
          have hnn : (0 : ℝ) ≤ (eps_rat r : ℝ) := le_of_lt (by exact_mod_cast eps_rat_pos hr)
          calc ‖(gridT r tIdx : ℂ)‖ * (eps_rat r : ℝ) ≤ 1 * (eps_rat r : ℝ) :=
                mul_le_mul_of_nonneg_right ht_le hnn
            _ = _ := one_mul _
        | true =>
          simp only [fCoef, epsC, norm_mul, norm_star, norm_zeta4, mul_one, heps_norm]
          have hnn : (0 : ℝ) ≤ (eps_rat r : ℝ) := le_of_lt (by exact_mod_cast eps_rat_pos hr)
          calc ‖(gridT r tIdx : ℂ)‖ * (eps_rat r : ℝ) ≤ 1 * (eps_rat r : ℝ) :=
                mul_le_mul_of_nonneg_right ht_le hnn
            _ = _ := one_mul _
    have hf_expand : ∀ ω v,
        (fProfile r tIdx ζ ω v : ℂ) = ∑ ch : InitSlot r, fCoef ch * charG (slotFreq ch ω) v := by
      intro ω v
      unfold fProfile
      push_cast
      rw [gProfile_complex_eq]
      unfold InitSlot
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [fCoef, slotFreq, charG_zero_left, mul_one]
      rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
      have hterm_add : ∀ x : Fin r,
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * (zeta4 (ζ x) * charG (ω x) v + star (zeta4 (ζ x)) * charG (-ω x) v) =
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * zeta4 (ζ x) * charG (ω x) v +
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * star (zeta4 (ζ x)) * charG (-ω x) v := fun _ => by ring
      simp_rw [hterm_add, Finset.sum_add_distrib]
      ring
    let hWeight (ω : Fin r → (Fin n → ZMod q)) (η : Fin (2 * r) → (Fin n → ZMod q)) (h : Fin s → V) : ℂ :=
      (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
      (∏ e : Fin (2 * r), match enumS S e with | none => 1 | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1)
    have hWeight_norm : ∀ ω η h, ‖hWeight ω η h‖ ≤ (2 : ℝ) ^ r := by
      intro ω η h
      unfold hWeight
      rw [norm_mul, norm_prod, norm_prod]
      have h1 : ∏ i : Fin s, ‖((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ s := by
        calc _ ≤ ∏ _i : Fin s, (2 : ℝ) := by
              refine prod_le_prod_real_aux _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hb := fProfile_mul_one_sub_bounds hr tIdx ζ ω (h i).1
              rw [abs_of_nonneg (by linarith)]
              exact hb.2
          _ = (2 : ℝ) ^ s := by simp
      have h2 : ∏ e : Fin (2 * r), ‖match enumS S e with | none => (1 : ℂ) | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1‖ = 1 := by
        refine Finset.prod_eq_one (fun e _ => ?_)
        cases enumS S e with
        | none => simp
        | some t =>
          rw [norm_prod]
          exact Finset.prod_eq_one (fun i _ => norm_charG _ _)
      rw [h2, mul_one]
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hphi_cs : ∀ (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r),
        ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
            ∑ η : Fin (2 * r) → (Fin n → ZMod q),
              ∑ h : Fin s → V,
                hWeight ω η h *
                  Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                  Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))‖ ≤
        (2 : ℝ) ^ r * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ) := by
      intro φx φy
      let W : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V) → ℝ :=
        fun p => (domLaw r (Fin n → ZMod q) p.1 : ℝ) *
          (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹
      have hW_nn : ∀ p, 0 ≤ W p := fun p => by
        have hd : (0 : ℝ) ≤ domLaw r (Fin n → ZMod q) p.1 := by exact_mod_cast domLaw_nonneg r p.1
        positivity
      have htri :
          ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                ∑ h : Fin s → V,
                  hWeight ω η h *
                    Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                    Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))‖ ≤
          (2 : ℝ) ^ r *
            ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
              W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1)‖ *
                ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1)‖ := by
        have hrew :
            ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η)) =
            ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
              (W p : ℂ) * hWeight p.1 p.2.1 p.2.2 *
                Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1) *
                Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun η _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          unfold W; push_cast; ring
        rw [hrew, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nn p)]
        have hw := hWeight_norm p.1 p.2.1 p.2.2
        have hnn : 0 ≤ W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1)‖ *
            ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1)‖ := by
          have := hW_nn p; positivity
        calc _ = ‖hWeight p.1 p.2.1 p.2.2‖ *
              (W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1)‖ *
                ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1)‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hw hnn
      have hcs := weighted_cauchy_schwarz W hW_nn
        (fun p => Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1))
        (fun p => Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1))
      have hsumX_eq :
          ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
            W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX S φx) p.1 p.2.1)‖ ^ 2 =
          parsevalEnergy V a hsm (makeSpecX S φx) := by
        unfold parsevalEnergy
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun η _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => by unfold W; ring)
      have hsumY_eq :
          ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
            W p * ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY S φy) p.1 p.2.1)‖ ^ 2 =
          parsevalEnergy V a hsl (makeSpecY S φy) := by
        unfold parsevalEnergy
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun η _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => by unfold W; ring)
      rw [hsumX_eq, hsumY_eq] at hcs
      have hsqrt_eq :
          Real.sqrt (parsevalEnergy V a hsm (makeSpecX S φx)) *
            Real.sqrt (parsevalEnergy V a hsl (makeSpecY S φy)) =
          Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ) := by
        rw [← Real.sqrt_mul (parsevalEnergy_nonneg V a hsm _),
            ← Real.sqrt_mul (hE_props S hS φx φy).1,
            (hE_props S hS φx φy).2.2.2.2]
      calc ‖_‖
          ≤ (2 : ℝ) ^ r * _ := htri
        _ ≤ (2 : ℝ) ^ r * (Real.sqrt (parsevalEnergy V a hsm (makeSpecX S φx)) *
              Real.sqrt (parsevalEnergy V a hsl (makeSpecY S φy))) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (2 : ℝ) ^ r * (Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ)) := by
            rw [hsqrt_eq]
        _ = _ := by ring
    -- Expand LHS over (φx, φy) identically to MainBarrier.lean
    have hexpand_S :
        ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
            (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
            (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
            (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
            (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
              then (1 : ℂ) else 0) =
        ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
          ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
            ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η)) := by
      have hinner_ω : ∀ ω : Fin r → (Fin n → ZMod q),
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
            (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
            (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
            (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
            (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
              then (1 : ℂ) else 0) =
          ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η)) := by
        intro ω
        have hfactor_η : ∀ (η : Fin (2 * r) → (Fin n → ZMod q)) (h : Fin s → V)
            (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r),
            ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
              (hWeight ω η h *
                Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η)) =
            ∑ x : Fin m → V, ∑ y : Fin l → V,
              (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
              (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
              (∏ e : Fin (2 * r), match enumS S e with
                | none => 1
                | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
          intro η h φx φy
          unfold Tsum
          let A0 : ℂ := (∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))
          let fx : (Fin m → V) → ℂ := fun x =>
            (bTuple a (p_rat r : ℝ) r h x : ℂ) *
              ∏ j : Fin m, charG (evalKernel (makeSpecX S φx) ω η ⟨j.1, by omega⟩) (x j).1
          let fy : (Fin l → V) → ℂ := fun y =>
            (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              ∏ k : Fin l, charG (evalKernel (makeSpecY S φy) ω η ⟨k.1, by omega⟩) (y k).1
          have hdist :
              A0 * (hWeight ω η h * (∑ x : Fin m → V, fx x) * (∑ y : Fin l → V, fy y)) =
              ∑ x : Fin m → V, ∑ y : Fin l → V, A0 * (hWeight ω η h * fx x * fy y) := by
            have h1 : hWeight ω η h * (∑ x : Fin m → V, fx x) = ∑ x : Fin m → V, hWeight ω η h * fx x :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
          change A0 * (hWeight ω η h * (∑ x : Fin m → V, fx x) * (∑ y : Fin l → V, fy y)) = _
          rw [hdist]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          dsimp only [A0, fx, fy]
          have hm_le_r : m ≤ r := by omega
          have hl_le_r : l ≤ r := by omega
          have hkerX : ∏ j : Fin m, charG (evalKernel (makeSpecX S φx) ω η ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1 =
              (∏ j : Fin m, charG (slotFreq (φx j) ω) (x j).1) *
              (∏ e : Fin (2 * r), match enumS S e with
                | none => 1
                | some t => ∏ j : Fin m, charG (evalCol (projXCol hm_le_r t) (η e) ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1) := by
            unfold evalKernel
            simp_rw [charG_add_left, Finset.prod_mul_distrib]
            congr 1
            · refine Finset.prod_congr rfl (fun j _ => ?_)
              congr 1; unfold evalInit makeSpecX slotFreq; simp [j.isLt]
              rcases φx j with _ | ⟨_ | _, i⟩ <;> rfl
            · simp_rw [charG_sum_left]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl (fun e _ => ?_)
              cases hopt : enumS S e with
              | none =>
                refine Finset.prod_eq_one (fun j _ => ?_)
                simp [makeSpecX, hopt, evalCol, colCoeff, charG_zero_left]
              | some t => refine Finset.prod_congr rfl (fun j _ => by simp only [makeSpecX, hopt])
          have hkerY : ∏ k : Fin l, charG (evalKernel (makeSpecY S φy) ω η ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1 =
              (∏ k : Fin l, charG (slotFreq (φy k) ω) (y k).1) *
              (∏ e : Fin (2 * r), match enumS S e with
                | none => 1
                | some t => ∏ k : Fin l, charG (evalCol (projYCol hl_le_r t) (η e) ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1) := by
            unfold evalKernel
            simp_rw [charG_add_left, Finset.prod_mul_distrib]
            congr 1
            · refine Finset.prod_congr rfl (fun k _ => ?_)
              congr 1; unfold evalInit makeSpecY slotFreq; simp [k.isLt]
              rcases φy k with _ | ⟨_ | _, i⟩ <;> rfl
            · simp_rw [charG_sum_left]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl (fun e _ => ?_)
              cases hopt : enumS S e with
              | none =>
                refine Finset.prod_eq_one (fun k _ => ?_)
                simp [makeSpecY, hopt, evalCol, colCoeff, charG_zero_left]
              | some t => refine Finset.prod_congr rfl (fun k _ => by simp only [makeSpecY, hopt])
          have heq_e :
              (∏ e : Fin (2 * r), match enumS S e with | none => (1 : ℂ) | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1) *
              (∏ e : Fin (2 * r), match enumS S e with | none => (1 : ℂ) | some t => ∏ j : Fin m, charG (evalCol (projXCol hm_le_r t) (η e) ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1) *
              (∏ e : Fin (2 * r), match enumS S e with | none => (1 : ℂ) | some t => ∏ k : Fin l, charG (evalCol (projYCol hl_le_r t) (η e) ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1) =
              ∏ e : Fin (2 * r), match enumS S e with
                | none => (1 : ℂ)
                | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun e _ => ?_)
            cases enumS S e with
            | none => simp
            | some t => exact (charG_crossing_factor hm_le_r hl_le_r t (η e) _ _ _).symm
          rw [hkerX, hkerY, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          unfold hWeight
          rw [← heq_e]
          ring
        symm
        calc ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
              ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V,
                      hWeight ω η h *
                        Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                        Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))
            = (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∑ h : Fin s → V,
                    ∑ x : Fin m → V, ∑ y : Fin l → V,
                      (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                      (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                      (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                      (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                      (∏ e : Fin (2 * r), match enumS S e with
                        | none => 1
                        | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun φx _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun φy _ => ?_)
                rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun η _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun h _ => hfactor_η η h φx φy)
          _ = ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                (∑ φx : Fin m → InitSlot r, ∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                (∑ φy : Fin l → InitSlot r, ∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∏ e : Fin (2 * r), match enumS S e with
                      | none => 1
                      | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                have hswap1 :
                    ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                        (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                        (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                        (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                        (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                        (∏ e : Fin (2 * r), match enumS S e with
                          | none => 1
                          | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) =
                    ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                      ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                        (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                        (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                        (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                        (∏ e : Fin (2 * r), match enumS S e with
                          | none => 1
                          | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                  rw [show ∀ (F : (Fin m → InitSlot r) → (Fin l → InitSlot r) → (Fin (2 * r) → (Fin n → ZMod q)) →
                        (Fin s → V) → (Fin m → V) → (Fin l → V) → ℂ),
                      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
                      (∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f) from fun F => by
                    calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f
                        = ∑ p : ((Fin m → InitSlot r) × (Fin l → InitSlot r)) × (Fin (2 * r) → (Fin n → ZMod q)),
                            ∑ q' : ((Fin s → V) × (Fin m → V)) × (Fin l → V),
                              F p.1.1 p.1.2 p.2 q'.1.1 q'.1.2 q'.2 := by simp only [Fintype.sum_prod_type]
                      _ = ∑ q' : ((Fin s → V) × (Fin m → V)) × (Fin l → V),
                            ∑ p : ((Fin m → InitSlot r) × (Fin l → InitSlot r)) × (Fin (2 * r) → (Fin n → ZMod q)),
                              F p.1.1 p.1.2 p.2 q'.1.1 q'.1.2 q'.2 := Finset.sum_comm
                      _ = _ := by simp only [Fintype.sum_prod_type]]
                rw [hswap1, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun h _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun y _ => ?_)
                let C0 : ℂ := (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                    (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ))
                let FX : (Fin m → InitSlot r) → ℂ := fun φx =>
                    ∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)
                let FY : (Fin l → InitSlot r) → ℂ := fun φy =>
                    ∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)
                let FE : (Fin (2 * r) → (Fin n → ZMod q)) → ℂ := fun η =>
                    ∏ e : Fin (2 * r), match enumS S e with
                      | none => 1
                      | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)
                change (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                    ∑ φx, ∑ φy, ∑ η, C0 * FX φx * FY φy * FE η =
                  C0 * (∑ φx, FX φx) * (∑ φy, FY φy) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ * ∑ η, FE η)
                have hfac_inner : ∑ φx, ∑ φy, ∑ η, C0 * FX φx * FY φy * FE η =
                    C0 * (∑ φx, FX φx) * (∑ φy, FY φy) * (∑ η, FE η) := by
                  calc _ = ∑ φx, ∑ φy, (C0 * FX φx * FY φy) * ∑ η, FE η :=
                          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm))
                    _ = (∑ φx, ∑ φy, C0 * FX φx * FY φy) * ∑ η, FE η := by simp_rw [← Finset.sum_mul]
                    _ = (∑ φx, (C0 * FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by
                          congr 1; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
                    _ = ((∑ φx, C0 * FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by rw [← Finset.sum_mul]
                    _ = (C0 * (∑ φx, FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by rw [← Finset.mul_sum]
                rw [hfac_inner]; ring
          _ = _ := by
                refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_)))
                rw [← hind_char h x y,
                    (Fintype.prod_sum (fun (j : Fin m) (ch : InitSlot r) => fCoef ch * charG (slotFreq ch ω) (x j).1)).symm,
                    (Fintype.prod_sum (fun (k : Fin l) (ch : InitSlot r) => fCoef ch * charG (slotFreq ch ω) (y k).1)).symm]
                simp_rw [← hf_expand ω]
      calc ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) * _
          = ∑ ω : Fin r → (Fin n → ZMod q),
              ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                (domLaw r (Fin n → ZMod q) ω : ℂ) *
                  (((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        ∑ h : Fin s → V,
                          hWeight ω η h *
                            Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                            Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))) := by
              refine Finset.sum_congr rfl (fun ω _ => ?_)
              rw [hinner_ω ω, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun φx _ => Finset.mul_sum _ _ _)
        _ = ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
              ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℂ) *
                  (((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        ∑ h : Fin s → V,
                          hWeight ω η h *
                            Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                            Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := by
              refine Finset.sum_congr rfl (fun φx _ => Finset.sum_congr rfl (fun φy _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hexpand_S]
    calc ‖∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, _‖
        ≤ ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ‖((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k)))‖ *
              ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V,
                      hWeight ω η h *
                        Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX S φx) ω η) *
                        Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY S φy) ω η))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun φx _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun φy _ => ?_))
          rw [norm_mul]
      _ ≤ ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            (wPhi φx φy : ℝ) *
              ((2 : ℝ) ^ r * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ)) := by
          refine Finset.sum_le_sum (fun φx _ => Finset.sum_le_sum (fun φy _ => ?_))
          have hcoef_le : ‖(∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))‖ ≤ (wPhi φx φy : ℝ) := by
            rw [norm_mul, norm_prod, norm_prod]
            unfold wPhi; push_cast
            exact mul_le_mul
              (prod_le_prod_real_aux _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hfCoef_le (φx j)))
              (prod_le_prod_real_aux _ _ _ (fun _ _ => norm_nonneg _) (fun k _ => hfCoef_le (φy k)))
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
              (Finset.prod_nonneg (fun j _ => by exact_mod_cast hepsC_nn (φx j)))
          exact mul_le_mul hcoef_le (hphi_cs φx φy) (norm_nonneg _) (hwPhi_nn φx φy)
      _ = (2 : ℝ) ^ r *
            ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
              (wPhi φx φy : ℝ) * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun φx _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun φy _ => by ring)
  -- Sum over S ∈ surv, average over (tIdx, ζ), and apply Cauchy-Schwarz over (S, φx, φy)!
  let S_cs : ℝ := ∑ S ∈ surv, ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
      (wPhi φx φy : ℝ) * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ)
  have hS_cs_nn : 0 ≤ S_cs :=
    Finset.sum_nonneg (fun S _ => Finset.sum_nonneg (fun φx _ => Finset.sum_nonneg (fun φy _ =>
      mul_nonneg (mul_nonneg (hwPhi_nn φx φy) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))))
  have hinner_tζ : ∀ (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4),
      |∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0| ≤ (2 : ℝ) ^ r * S_cs := by
    intro tIdx ζ
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    have hCeq :
        ((∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
              bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
            else 0 : ℝ) : ℂ) =
        ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
          ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0) := by
      push_cast
      have hterm : ∀ ω (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
          (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))
          else 0) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0)) := by
        intro ω h x y
        by_cases hnz : bTuple a (p_rat r : ℝ) r h x = 0 ∨ bTuple a (p_rat r : ℝ) r h y = 0
        · rcases hnz with h0 | h0 <;> simp [h0]
        · push Not at hnz
          have hinjx : Function.Injective (Fin.append h x) := by
            by_contra hc; unfold bTuple at hnz; simp [hc] at hnz
          have hinjy : Function.Injective (Fin.append h y) := by
            by_contra hc; unfold bTuple at hnz; simp [hc] at hnz
          have hactI : ¬ has3AP (tupleSet h ∪ tupleSet x) := by
            intro h3; apply hnz.1; unfold bTuple; simp [ha_act_real _ h3]
          have hactJ : ¬ has3AP (tupleSet h ∪ tupleSet y) := by
            intro h3; apply hnz.2; unfold bTuple; simp [ha_act_real _ h3]
          let z : Fin (s + (m + l)) → (Fin n → ZMod q) := fun idx0 =>
            slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) (eSlot.symm idx0)
          have heval_eq : ∀ i : Fin (Fintype.card (CrossingTriple s m l)),
              evalLinForm (vecs i) z =
              ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p := by
            intro i; unfold evalLinForm vecs z
            exact (Fintype.sum_equiv eSlot _ _ (fun p => by simp)).symm
          have hiff : has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) ↔
              ∃ i : Fin (Fintype.card (CrossingTriple s m l)), evalLinForm (vecs i) z = 0 := by
            rw [crossing_iff_exists_triple hq2 h x y hinjx hinjy hactI hactJ]
            constructor
            · rintro ⟨t, ht⟩; exact ⟨eCT.symm t, by rw [heval_eq]; simpa using ht⟩
            · rintro ⟨i, hi⟩; exact ⟨eCT i, by rwa [← heval_eq]⟩
          have hie := lemma_short_ie vecs hvecs_ne z
          have hieC :
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then (1 : ℂ) else 0) =
              ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
                (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                  then (1 : ℂ) else 0) := by
            have hcast : (((if ∃ i, evalLinForm (vecs i) z = 0 then (1 : ℤ) else 0 : ℤ)) : ℂ) =
                (((∑ S ∈ surv, (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (vecs i) z = 0 then (1 : ℤ) else 0) : ℤ)) : ℂ) :=
              congrArg Int.cast hie
            simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
                       apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero] at hcast
            simp only [hiff]
            refine hcast.trans (Finset.sum_congr rfl (fun S _ => ?_))
            simp only [heval_eq]
          have hmul1 :
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))
              else 0) =
              ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))) *
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then (1 : ℂ) else 0) := by
            split_ifs <;> ring
          rw [hmul1, hieC, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => by ring)
      have hrew_cast : ∀ (ω : Fin r → (Fin n → ZMod q)) (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
          ((if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0 : ℝ) : ℂ) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0)) := by
        intro ω h x y
        rw [← hterm ω h x y]
        split_ifs
        · simp only [Complex.ofReal_mul, Complex.ofReal_prod]
        · simp
      simp_rw [hrew_cast]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l → V))) (t := surv)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → V))) (t := surv)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s → V))) (t := surv)]
      have hmul_out : ∀ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ∑ S ∈ surv, ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (-1 : ℂ) ^ (S.card - 1) *
                ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((domLaw r (Fin n → ZMod q) ω : ℂ) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) := by
        intro ω
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        have hpullS :
            ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (-1 : ℂ) ^ (S.card - 1) *
                ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) =
            (-1 : ℂ) ^ (S.card - 1) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
        rw [hpullS]; ring
      simp_rw [hmul_out]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun S _ => by rw [Finset.mul_sum]; push_cast; rfl)
    rw [hCeq]
    calc ‖∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) * _‖
        ≤ ∑ S ∈ surv, ‖(-1 : ℂ) ^ (S.card - 1) * _‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ surv,
            ((2 : ℝ) ^ r *
              ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                (wPhi φx φy : ℝ) * Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ)) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact hS_cs_bound tIdx ζ S hS
      _ = (2 : ℝ) ^ r * S_cs := by rw [← Finset.mul_sum]
  -- Average over (tIdx, ζ) and multiply by p^{-s}/(s!m!l!)
  have hpanel_le : |panelTerm V a r s m l| ≤ (d_nat : ℝ) ^ s * (2 : ℝ) ^ r * S_cs := by
    have hexp_abs :
        |expectAll r (fun tIdx ζ ω =>
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
              bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
            else 0)| ≤ (2 : ℝ) ^ r * S_cs := by
      unfold expectAll
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
              |∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q), _|
          ≤ ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
              ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                |∑ ω : Fin r → (Fin n → ZMod q), _| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
              ∑ _tIdx : Fin (r + 1), ∑ _ζ : Fin r → Fin 4, ((2 : ℝ) ^ r * S_cs) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun tIdx _ => Finset.sum_le_sum (fun ζ _ => hinner_tζ tIdx ζ)))
              (by positivity)
        _ = (2 : ℝ) ^ r * S_cs := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
                       Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h1 : (r + 1 : ℝ) ≠ 0 := by positivity
            have h2 : (4 ^ r : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [h1, h2]
    have hfac_ge1 : (1 : ℝ) ≤ (s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
      have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have h3 : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
      have h12 : (1 : ℝ) ≤ (s.factorial : ℝ) * (m.factorial : ℝ) := by nlinarith
      nlinarith
    have hpref_le : ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) ≤
        (d_nat : ℝ) ^ s := by
      calc _ ≤ ((p_rat r : ℝ) ^ s)⁻¹ := div_le_self (by positivity) hfac_ge1
        _ = (d_nat : ℝ) ^ s := by rw [hp_eq_inv_d, inv_pow, inv_inv]
    unfold panelTerm
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (d_nat : ℝ) ^ s * ((2 : ℝ) ^ r * S_cs) :=
          mul_le_mul hpref_le hexp_abs (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- Apply Cauchy-Schwarz on S_cs^2 ≤ sumBase * sumGain!
  have hS_cs_sq : S_cs ^ 2 ≤ (sumBase : ℝ) * (sumGain : ℝ) := by
    let idxP := surv ×ˢ ((Finset.univ : Finset (Fin m → InitSlot r)) ×ˢ (Finset.univ : Finset (Fin l → InitSlot r)))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq idxP
      (fun p => Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_base_rat p.1 p.2.1 p.2.2 : ℝ))
      (fun p => Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_gain_rat p.1 p.2.1 p.2.2 : ℝ))
    have hL : ∑ p ∈ idxP,
        (Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_base_rat p.1 p.2.1 p.2.2 : ℝ)) *
        (Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_gain_rat p.1 p.2.1 p.2.2 : ℝ)) = S_cs := by
      unfold idxP S_cs
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun φx _ => Finset.sum_congr rfl (fun φy _ => ?_)))
      have hsq : Real.sqrt (wPhi φx φy : ℝ) * Real.sqrt (wPhi φx φy : ℝ) = (wPhi φx φy : ℝ) :=
        Real.mul_self_sqrt (hwPhi_nn φx φy)
      calc _ = (Real.sqrt (wPhi φx φy : ℝ) * Real.sqrt (wPhi φx φy : ℝ)) *
            Real.sqrt (E_base_rat S φx φy : ℝ) * Real.sqrt (E_gain_rat S φx φy : ℝ) := by ring
        _ = _ := by rw [hsq]
    have hR1 : ∑ p ∈ idxP,
        (Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_base_rat p.1 p.2.1 p.2.2 : ℝ)) ^ 2 = (sumBase : ℝ) := by
      unfold idxP sumBase; push_cast
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun S hS => Finset.sum_congr rfl (fun φx _ => Finset.sum_congr rfl (fun φy _ => ?_)))
      rw [mul_pow, Real.sq_sqrt (hwPhi_nn φx φy), Real.sq_sqrt (hE_props S hS φx φy).1]
    have hR2 : ∑ p ∈ idxP,
        (Real.sqrt (wPhi p.2.1 p.2.2 : ℝ) * Real.sqrt (E_gain_rat p.1 p.2.1 p.2.2 : ℝ)) ^ 2 = (sumGain : ℝ) := by
      unfold idxP sumGain; push_cast
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun S hS => Finset.sum_congr rfl (fun φx _ => Finset.sum_congr rfl (fun φy _ => ?_)))
      rw [mul_pow, Real.sq_sqrt (hwPhi_nn φx φy), Real.sq_sqrt (hE_props S hS φx φy).2.1]
    rwa [hL, hR1, hR2] at hcs
  -- Square hpanel_le and substitute hS_cs_sq!
  have he_sq : (-pQ) ^ 2 ≤ (panelCost r : ℚ) ^ 2 * A_rat * B_rat * (d_nat : ℚ) ^ (2 * s) := by
    have hR : ((-pQ : ℚ) : ℝ) ^ 2 ≤
        ((panelCost r : ℚ) ^ 2 * A_rat * B_rat * (d_nat : ℚ) ^ (2 * s) : ℝ) := by
      have habs : |((-pQ : ℚ) : ℝ)| ≤ (d_nat : ℝ) ^ s * (2 : ℝ) ^ r * S_cs := by
        push_cast; rw [abs_neg, ← hpQ]; exact hpanel_le
      have hsq1 : ((-pQ : ℚ) : ℝ) ^ 2 ≤ ((d_nat : ℝ) ^ s * (2 : ℝ) ^ r * S_cs) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((-pQ : ℚ) : ℝ), hS_cs_nn, hd_pos]) habs
      have hK_ne : (K_norm : ℝ) ≠ 0 := ne_of_gt hK_pos
      have hcost_eq : (panelCost r : ℝ) = (2 : ℝ) ^ r * (K_norm : ℝ) := by
        unfold panelCost K_norm
        push_cast
        rw [show (2 : ℝ) ^ (3 * r) = (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) by rw [← pow_add]; congr 1; omega]
        ring
      calc ((-pQ : ℚ) : ℝ) ^ 2
          ≤ ((d_nat : ℝ) ^ s * (2 : ℝ) ^ r * S_cs) ^ 2 := hsq1
        _ = (d_nat : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * r) * S_cs ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ (d_nat : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * r) * ((sumBase : ℝ) * (sumGain : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_cs_sq (by positivity)
        _ = ((2 : ℝ) ^ r * (K_norm : ℝ)) ^ 2 * ((sumBase : ℝ) / (K_norm : ℝ)) *
              ((sumGain : ℝ) / (K_norm : ℝ)) * (d_nat : ℝ) ^ (2 * s) := by
            have h2pow : ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
            field_simp [hK_ne]
            rw [h2pow]; ring
        _ = ((panelCost r : ℚ) ^ 2 * A_rat * B_rat * (d_nat : ℚ) ^ (2 * s) : ℝ) := by
            unfold A_rat B_rat
            push_cast
            rw [hcost_eq]
    exact_mod_cast hR
  refine ⟨A_rat, B_rat, -pQ, ?_, hA_nn, hB_nn, hdA_le, hdB_le, he_sq⟩
  push_cast
  rw [hpQ]

end GenuinePanelEnergies

end LasserreMaskInstantiation
