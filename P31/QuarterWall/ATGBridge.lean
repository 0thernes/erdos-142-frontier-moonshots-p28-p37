import QuarterWall.Core
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# OpenAI Arithmetic Tensor Geometry (Dec 2026) ↔ Erdős #142 Bridge (`QuarterWall.ATGBridge`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Formalizes the structural algebraic bridge and exact scaling barrier connecting
OpenAI's *Arithmetic Tensor Geometry* (December 9, 2026) with Erdős Problem #142:

1. **Theorem ATG-1 (`matrix_rank_mod_prime_le_rat_rank`, `atg_2adic_rank_stability`,
   `atg_composite_decomposition_rank_bound`)**:
   For ANY prime `p`, integer matrix `M : Matrix (Fin m) (Fin n) ℤ`, and `p`-divisible integer
   perturbation `E` (`∀ i j, (p : ℤ) ∣ E i j`),
   `rank_{𝔽_p}(M mod p) ≤ rank_ℚ(M + E)`.
   Specializing to `p = 2` and `2^q • B` (`q ≥ 1`) gives unconditional 2-adic rank stability,
   and combining with field rank subadditivity gives the ATG composite decomposition bound:
   `M = A + R + 2^q • B → rank_{𝔽_2}(M mod 2) ≤ rank_ℚ(A) + rank_ℚ(R)`.

2. **Exact Combinatorial Salem–Spencer / Behrend Restriction for ATG Lemma 4.3
   (`behrend_coordinate_restriction_diagonal`, `exists_atg_lemma43_diagonal_restriction`)**:
   Machine-checks that any 3-AP-free set `B ⊆ {0, ..., M-1}` with `3 * M ≤ n` induces an exact
   coordinate restriction of the matrix-multiplication tensor `⟨n, n, n⟩` onto the diagonal
   tensor `D_{ABC}(M * |B|)`, and therefore `⟨n, n, n⟩` restricts to an exact diagonal tensor
   of size `(n / 3) * rothNumberNat (n / 3)`.

3. **Theorem ATG-2 (`atg_behrend_scaling_barrier`, `mm_flattening_rank_eq_sq`,
   `atg_subquadratic_invariant_implies_quarter_bound`)**:
   - The bipartite flattening rank of `⟨n, n, n⟩` is EXACTLY `n^2` over every field (`ℚ`, `𝔽_2`).
   - Any monotone tensor invariant `Φ` with `Φ(D(r)) = r` and `Φ(⟨n, n, n⟩) ≤ C * n^ω` for
     `ω ≥ 2` yields only `r_3(M) ≤ C * 3^ω * M^(ω - 1)`, which is asymptotically **VACUOUS**
     (`≁ o(M)` and worse than the trivial bound `r_3(M) ≤ M` when `C ≥ 1`), so single-copy
     ATG Lemma 4.3 with any flattening-dominating invariant (`Φ(⟨n,n,n⟩) ≥ n^2`) CANNOT recover
     even qualitative Roth's theorem, let alone `s = 1/4`.
   - Conversely, ANY monotone invariant beating `n^2` by `exp(-c (log n)^(1/4))`
     (`Φ(⟨n, n, n⟩) ≤ n^2 * exp(-c (log n)^(1/4))`) WOULD unconditionally imply
     `ConstantQuarterBound` (`s = 1/4`) on Mathlib's verbatim `rothNumberNat`.
-/

open Finset Filter

namespace QuarterWall.ATGBridge

/-! ### Part 1: Theorem ATG-1 — Modular & 2-adic Rank Stability -/

/-- Subadditivity of `Matrix.rank` over any field `K`. -/
theorem matrix_rank_add_le {m n : Type*} [Fintype m] [Fintype n] {K : Type*} [Field K]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono : Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank K (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
        Submodule K (m → K)) :=
    Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

/-- Key lifting lemma: if columns of an integer matrix `M` are linearly independent over `ZMod p`
for a prime `p`, then the same columns are linearly independent over `ℚ`. -/
theorem linearIndependent_rat_of_mod_prime {m n p : ℕ} [Fact (Nat.Prime p)]
    {ι : Type*} [Fintype ι] (M : Matrix (Fin m) (Fin n) ℤ) (idx : ι → Fin n)
    (hli_p : LinearIndependent (ZMod p)
      (fun k : ι => (M.map (Int.castRingHom (ZMod p))).col (idx k))) :
    LinearIndependent ℚ (fun k : ι => (M.map (Int.castRingHom ℚ)).col (idx k)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hli_p ⊢
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨k₀, hk₀⟩ := hne
  -- Step 1: Clear rational denominators with `D = ∏ k, (g k).den > 0`
  let D : ℕ := ∏ k : ι, (g k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => Rat.den_pos (g k)
  let z : ι → ℤ := fun k => (g k).num * ((D / (g k).den : ℕ) : ℤ)
  have hz_cast : ∀ k : ι, (z k : ℚ) = (D : ℚ) * g k := by
    intro k
    have hdvd : (g k).den ∣ D := Finset.dvd_prod_of_mem (fun j => (g j).den) (Finset.mem_univ k)
    have hden_ne : ((g k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (g k))
    simp only [z, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden_ne]
    calc ((g k).num : ℚ) * ((D : ℚ) / ((g k).den : ℚ))
        = (D : ℚ) * (((g k).num : ℚ) / ((g k).den : ℚ)) := by ring
      _ = (D : ℚ) * g k := by rw [Rat.num_div_den]
  have hz₀_ne : z k₀ ≠ 0 := by
    intro hz0
    have hq0 : (D : ℚ) * g k₀ = 0 := by rw [← hz_cast k₀, hz0, Int.cast_zero]
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact hk₀ ((mul_eq_zero.mp hq0).resolve_left hD_ne)
  have hz_sum : ∀ i : Fin m, ∑ k : ι, z k * M i (idx k) = 0 := by
    intro i
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hi : ∑ k : ι, g k * (M i (idx k) : ℚ) = 0 := by
      have hcoord := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.map_apply]
        using hcoord
    calc ∑ k : ι, (z k : ℚ) * (M i (idx k) : ℚ)
        = ∑ k : ι, ((D : ℚ) * g k) * (M i (idx k) : ℚ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hz_cast k]
      _ = (D : ℚ) * ∑ k : ι, g k * (M i (idx k) : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hi, mul_zero]
  -- Step 2: Divide out `d = gcd_k |z k| > 0` to obtain a primitive integer relation `w`
  let d : ℕ := Finset.univ.gcd (fun k : ι => (z k).natAbs)
  have hd_dvd_abs : ∀ k : ι, d ∣ (z k).natAbs :=
    fun k => Finset.gcd_dvd (Finset.mem_univ k)
  have hd_pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have h0 : 0 ∣ (z k₀).natAbs := hd0 ▸ hd_dvd_abs k₀
    exact hz₀_ne (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp h0))
  have hd_dvd_z : ∀ k : ι, (d : ℤ) ∣ z k := fun k =>
    (Int.natCast_dvd_natCast.mpr (hd_dvd_abs k)).trans (Int.natAbs_dvd.mpr dvd_rfl)
  let w : ι → ℤ := fun k => z k / (d : ℤ)
  have hdw : ∀ k : ι, (d : ℤ) * w k = z k := fun k => Int.mul_ediv_cancel' (hd_dvd_z k)
  have hw_sum : ∀ i : Fin m, ∑ k : ι, w k * M i (idx k) = 0 := by
    intro i
    have hmul : (d : ℤ) * ∑ k : ι, w k * M i (idx k) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k : ι, (d : ℤ) * (w k * M i (idx k))
          = ∑ k : ι, ((d : ℤ) * w k) * M i (idx k) := by
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : ι, z k * M i (idx k) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hdw k]
        _ = 0 := hz_sum i
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
    exact (mul_eq_zero.mp hmul).resolve_left hd_ne
  -- Step 3: Not all `w k` are divisible by `p` (else `p * d ∣ d`, contradicting `p.Prime`)
  have hnot_all_dvd : ∃ k₁ : ι, ¬ ((p : ℤ) ∣ w k₁) := by
    by_contra hall
    push Not at hall
    have hpd_dvd : ∀ k ∈ (Finset.univ : Finset ι), p * d ∣ (z k).natAbs := by
      intro k _
      have h1 : (p : ℤ) * (d : ℤ) ∣ (d : ℤ) * w k := by
        obtain ⟨t, ht⟩ := hall k
        refine ⟨t, ?_⟩
        rw [ht]
        ring
      rw [hdw k, ← Int.natCast_mul] at h1
      exact Int.natCast_dvd.mp h1
    have hpd_d : p * d ∣ d := Finset.dvd_gcd hpd_dvd
    have hp_dvd_one : p ∣ 1 := by
      obtain ⟨t, ht⟩ := hpd_d
      refine ⟨t, ?_⟩
      have : d * (p * t) = d * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hd_pos this.symm
    exact (Fact.out : Nat.Prime p).not_dvd_one hp_dvd_one
  obtain ⟨k₁, hk₁⟩ := hnot_all_dvd
  -- Step 4: Reduce `w` modulo `p` to contradict `ZMod p`-linear independence
  have hw_mod_sum :
      ∑ k : ι, ((w k : ℤ) : ZMod p) • (M.map (Int.castRingHom (ZMod p))).col (idx k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.map_apply,
      Int.coe_castRingHom, Pi.zero_apply]
    have hcast := congrArg (Int.castRingHom (ZMod p)) (hw_sum i)
    simpa [map_sum, map_mul] using hcast
  have hk₁_zero : ((w k₁ : ℤ) : ZMod p) = 0 := hli_p (fun k => (w k : ZMod p)) hw_mod_sum k₁
  exact hk₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd (w k₁) p).mp hk₁_zero)

/-- **Theorem ATG-1a:** For any prime `p` and integer matrix `M`,
`rank_{𝔽_p}(M mod p) ≤ rank_ℚ(M)`. -/
theorem matrix_rank_mod_prime_le_rat_rank {m n p : ℕ} [Fact (Nat.Prime p)]
    (M : Matrix (Fin m) (Fin n) ℤ) :
    Matrix.rank (M.map (Int.castRingHom (ZMod p))) ≤
      Matrix.rank (M.map (Int.castRingHom ℚ)) := by
  classical
  let Mp := M.map (Int.castRingHom (ZMod p))
  let Mq := M.map (Int.castRingHom ℚ)
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ :=
    exists_linearIndependent (ZMod p) (Set.range Mp.col)
  have hS_fin : S.Finite := (Set.finite_range Mp.col).subset hS_sub
  let : Fintype S := hS_fin.fintype
  let idx : S → Fin n := fun v => Classical.choose (hS_sub v.2)
  have hidx : ∀ v : S, Mp.col (idx v) = v.1 := fun v => Classical.choose_spec (hS_sub v.2)
  have hli_p : LinearIndependent (ZMod p) (fun v : S => Mp.col (idx v)) := by
    convert hS_li using 1
    funext v
    exact hidx v
  have hli_q : LinearIndependent ℚ (fun v : S => Mq.col (idx v)) :=
    linearIndependent_rat_of_mod_prime M idx hli_p
  have hcard_p : Mp.rank = Fintype.card S := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hS_span]
    have h := finrank_span_eq_card hS_li
    rwa [Subtype.range_coe] at h
  calc Mp.rank
      = Fintype.card S := hcard_p
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun v : S => Mq.col (idx v)))) :=
        (finrank_span_eq_card hli_q).symm
    _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range Mq.col)) := by
        apply Submodule.finrank_mono
        apply Submodule.span_mono
        rintro _ ⟨v, rfl⟩
        exact ⟨idx v, rfl⟩
    _ = Mq.rank := (Matrix.rank_eq_finrank_span_cols Mq).symm

/-- **Theorem ATG-1b:** Perturbing `M` by any entrywise `p`-divisible integer matrix `E`
preserves the `𝔽_p` rank lower bound on `rank_ℚ(M + E)`. -/
theorem matrix_rank_mod_prime_le_rat_rank_perturbed {m n p : ℕ} [Fact (Nat.Prime p)]
    (M E : Matrix (Fin m) (Fin n) ℤ) (hE : ∀ i j, (p : ℤ) ∣ E i j) :
    Matrix.rank (M.map (Int.castRingHom (ZMod p))) ≤
      Matrix.rank ((M + E).map (Int.castRingHom ℚ)) := by
  have hmod : (M + E).map (Int.castRingHom (ZMod p)) = M.map (Int.castRingHom (ZMod p)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Int.coe_castRingHom, Int.cast_add]
    have h0 : (E i j : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (E i j) p).mpr (hE i j)
    rw [h0, add_zero]
  rw [← hmod]
  exact matrix_rank_mod_prime_le_rat_rank (M + E)

/-- **Theorem ATG-1c (Unconditional 2-adic Rank Stability):**
For every `q ≥ 1` and arbitrary integer matrices `M, B`,
`rank_{𝔽_2}(M mod 2) ≤ rank_ℚ(M + 2^q • B)`. -/
theorem atg_2adic_rank_stability {m n q : ℕ} (hq : 1 ≤ q)
    (M B : Matrix (Fin m) (Fin n) ℤ) :
    Matrix.rank (M.map (Int.castRingHom (ZMod 2))) ≤
      Matrix.rank ((M + ((2 : ℤ) ^ q) • B).map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply matrix_rank_mod_prime_le_rat_rank_perturbed M (((2 : ℤ) ^ q) • B)
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdvd : (2 : ℤ) ∣ (2 : ℤ) ^ q := dvd_pow_self (2 : ℤ) (by omega)
  exact dvd_mul_of_dvd_left hdvd (B i j)

/-- **Theorem ATG-1d (ATG Composite Decomposition Bound):**
Whenever `M = A + R + 2^q • B` over `ℤ` with `q ≥ 1`,
`rank_{𝔽_2}(M mod 2) ≤ rank_ℚ(A) + rank_ℚ(R)`. -/
theorem atg_composite_decomposition_rank_bound {m n q : ℕ} (hq : 1 ≤ q)
    (M A R B : Matrix (Fin m) (Fin n) ℤ)
    (hdecomp : M = A + R + ((2 : ℤ) ^ q) • B) :
    Matrix.rank (M.map (Int.castRingHom (ZMod 2))) ≤
      Matrix.rank (A.map (Int.castRingHom ℚ)) + Matrix.rank (R.map (Int.castRingHom ℚ)) := by
  have hAR : A + R = M + ((2 : ℤ) ^ q) • (-B) := by
    rw [hdecomp, smul_neg]
    abel
  have h1 := atg_2adic_rank_stability hq M (-B)
  rw [← hAR] at h1
  have hmap : (A + R).map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) + R.map (Int.castRingHom ℚ) := by
    ext i j
    simp [Matrix.map_apply, Matrix.add_apply]
  rw [hmap] at h1
  exact h1.trans (matrix_rank_add_le (A.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)))

/-! ### Part 2: Exact Combinatorial Salem–Spencer / Behrend Restriction for ATG Lemma 4.3 -/

/-- The `n × n × n` matrix multiplication tensor `⟨n, n, n⟩` in basis coordinates:
entry `(a, b, c) ∈ (Fin n × Fin n)^3` is `1` iff `a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1`. -/
def mmTensor (n : ℕ) (a b c : Fin n × Fin n) : ℕ :=
  if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

/-- Bipartite flattening of `⟨n, n, n⟩` across cut `{A}` vs `{B, C}` over any semiring `K`. -/
def mmFlattening (n : ℕ) (K : Type*) [Semiring K] :
    Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) K :=
  fun a bc => if a.2 = bc.1.1 ∧ bc.1.2 = bc.2.1 ∧ bc.2.2 = a.1 then 1 else 0

/-- The bipartite flattening rank of `⟨n, n, n⟩` is **EXACTLY `n^2`** over every field `K`
(including `ℚ` and `𝔽_2`). -/
theorem mm_flattening_rank_eq_sq (n : ℕ) (K : Type*) [Field K] :
    (mmFlattening n K).rank = n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle : (mmFlattening 0 K).rank ≤ Fintype.card (Fin 0 × Fin 0) :=
      Matrix.rank_le_card_height _
    simp at hle
    exact hle
  · apply le_antisymm
    · calc (mmFlattening n K).rank
          ≤ Fintype.card (Fin n × Fin n) := Matrix.rank_le_card_height _
        _ = n ^ 2 := by simp [pow_two]
    · let c : Fin n × Fin n → (Fin n × Fin n) × (Fin n × Fin n) :=
        fun p => ((p.2, ⟨0, hn⟩), (⟨0, hn⟩, p.1))
      have hsub : (mmFlattening n K).submatrix id c =
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) K) := by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp only [Matrix.submatrix_apply, id_eq, mmFlattening, c, Matrix.one_apply, Prod.mk.injEq]
        by_cases h : i₁ = i₂ ∧ k₁ = k₂
        · rcases h with ⟨rfl, rfl⟩
          simp
        · simp [h]
          intro hk hi
          exact h ⟨hi.symm, hk⟩
      calc n ^ 2
          = Fintype.card (Fin n × Fin n) := by simp [pow_two]
        _ = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) K).rank := Matrix.rank_one.symm
        _ = ((mmFlattening n K).submatrix id c).rank := by rw [hsub]
        _ ≤ (mmFlattening n K).rank := Matrix.rank_submatrix_le _ _ _

/-- **Exact Salem–Spencer / Behrend Coordinate Restriction (ATG Lemma 4.3):**
For any `M, n : ℕ` with `3 * M ≤ n` and any 3-AP-free set `B ⊆ Finset.range M`,
the three explicit wire maps
- `wireAB (x, b) = (x, x + b)`
- `wireBC (x, b) = (x + b, x + 2 * b)`
- `wireCA (x, b) = (x + 2 * b, x)`
restrict the matrix multiplication tensor `⟨n, n, n⟩` identically to the diagonal tensor
`D_{ABC}(M * B.card)`! -/
theorem behrend_coordinate_restriction_diagonal {n M : ℕ} (h3M : 3 * M ≤ n)
    (B : Finset ℕ) (hB_sub : B ⊆ Finset.range M) (hB_ap : ThreeAPFree (B : Set ℕ)) :
    ∃ (wireAB wireBC wireCA : Fin M × {b : ℕ // b ∈ B} → Fin n × Fin n),
      ∀ p₁ p₂ p₃ : Fin M × {b : ℕ // b ∈ B},
        mmTensor n (wireAB p₁) (wireBC p₂) (wireCA p₃) =
          if p₁ = p₂ ∧ p₂ = p₃ then 1 else 0 := by
  have hb_lt : ∀ b : {b : ℕ // b ∈ B}, b.1 < M :=
    fun b => Finset.mem_range.mp (hB_sub b.2)
  let wireAB : Fin M × {b : ℕ // b ∈ B} → Fin n × Fin n := fun p =>
    (⟨p.1.1, by omega⟩, ⟨p.1.1 + p.2.1, by have := hb_lt p.2; omega⟩)
  let wireBC : Fin M × {b : ℕ // b ∈ B} → Fin n × Fin n := fun p =>
    (⟨p.1.1 + p.2.1, by have := hb_lt p.2; omega⟩,
     ⟨p.1.1 + 2 * p.2.1, by have := hb_lt p.2; omega⟩)
  let wireCA : Fin M × {b : ℕ // b ∈ B} → Fin n × Fin n := fun p =>
    (⟨p.1.1 + 2 * p.2.1, by have := hb_lt p.2; omega⟩, ⟨p.1.1, by omega⟩)
  refine ⟨wireAB, wireBC, wireCA, fun p₁ p₂ p₃ => ?_⟩
  unfold mmTensor
  have hiff : ((wireAB p₁).2 = (wireBC p₂).1 ∧ (wireBC p₂).2 = (wireCA p₃).1 ∧
      (wireCA p₃).2 = (wireAB p₁).1) ↔ (p₁ = p₂ ∧ p₂ = p₃) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := by
        simpa [wireAB, wireBC] using congrArg Fin.val h1
      have e2 : p₂.1.1 + 2 * p₂.2.1 = p₃.1.1 + 2 * p₃.2.1 := by
        simpa [wireBC, wireCA] using congrArg Fin.val h2
      have e3 : p₃.1.1 = p₁.1.1 := by
        simpa [wireCA, wireAB] using congrArg Fin.val h3
      -- Add `e1` and `e2` using `e3`: `b₁ + b₂ = 2 * b₃ = b₃ + b₃`
      have hap : p₁.2.1 + p₂.2.1 = p₃.2.1 + p₃.2.1 := by omega
      have hb13 : p₁.2.1 = p₃.2.1 := hB_ap p₁.2.2 p₃.2.2 p₂.2.2 hap
      have hb12 : p₁.2.1 = p₂.2.1 := by omega
      have hx12 : p₁.1.1 = p₂.1.1 := by omega
      have hp12 : p₁ = p₂ := Prod.ext (Fin.ext hx12) (Subtype.ext hb12)
      have hp23 : p₂ = p₃ := Prod.ext (Fin.ext (by omega)) (Subtype.ext (by omega))
      exact ⟨hp12, hp23⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  exact if_congr hiff rfl rfl

/-- Specializing `behrend_coordinate_restriction_diagonal` to a maximum 3-AP-free subset of
`Finset.range (n / 3)`: `⟨n, n, n⟩` restricts to an exact diagonal tensor of size
`(n / 3) * rothNumberNat (n / 3)`. -/
theorem exists_atg_lemma43_diagonal_restriction (n : ℕ) :
    ∃ (B : Finset ℕ)
      (wireAB wireBC wireCA : Fin (n / 3) × {b : ℕ // b ∈ B} → Fin n × Fin n),
      Fintype.card (Fin (n / 3) × {b : ℕ // b ∈ B}) = (n / 3) * rothNumberNat (n / 3) ∧
      ∀ p₁ p₂ p₃,
        mmTensor n (wireAB p₁) (wireBC p₂) (wireCA p₃) =
          if p₁ = p₂ ∧ p₂ = p₃ then 1 else 0 := by
  obtain ⟨B, hB_sub, hB_card, hB_ap⟩ := addRothNumber_spec (Finset.range (n / 3))
  have h3M : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  obtain ⟨wAB, wBC, wCA, hdiag⟩ := behrend_coordinate_restriction_diagonal h3M B hB_sub hB_ap
  refine ⟨B, wAB, wBC, wCA, ?_, hdiag⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hB_card]
  rfl

/-! ### Part 3: Theorem ATG-2 — Scaling Barrier & Sub-Quadratic Equivalence -/

/-- Abstract interface for any monotone tensor invariant `Φ` (rank, border rank, asymptotic
rank, or ATG spectral functional) evaluated on diagonal tensors `D(r)` and `⟨n, n, n⟩`,
normalized by `Φ(D(r)) = r` and respecting the exact Lemma 4.3 restriction
`D((n/3) * r_3(n/3)) ⪯ ⟨n, n, n⟩` certified by `exists_atg_lemma43_diagonal_restriction`. -/
structure MonotoneTensorInvariant where
  valDiag : ℕ → ℝ
  valMM : ℕ → ℝ
  diag_eq : ∀ r : ℕ, valDiag r = (r : ℝ)
  mono_lemma43 : ∀ n : ℕ, valDiag ((n / 3) * rothNumberNat (n / 3)) ≤ valMM n

/-- Fundamental ATG Lemma 4.3 extraction bound for any monotone tensor invariant `Φ`:
`M * r_3(M) ≤ Φ(⟨3M, 3M, 3M⟩)`. -/
theorem atg_invariant_roth_upper (Φ : MonotoneTensorInvariant) (M : ℕ) :
    (M : ℝ) * (rothNumberNat M : ℝ) ≤ Φ.valMM (3 * M) := by
  have h := Φ.mono_lemma43 (3 * M)
  have hdiv : 3 * M / 3 = M := Nat.mul_div_right M (by norm_num)
  rw [hdiv, Φ.diag_eq, Nat.cast_mul] at h
  exact h

/-- **Theorem ATG-2a (ATG–Behrend Scaling Barrier):**
If `Φ(⟨n, n, n⟩) ≤ C * n^ω` with `C > 0` and `ω ≥ 2`, then:
1. Single-copy ATG Lemma 4.3 yields `r_3(M) ≤ C * 3^ω * M^(ω - 1)` for all `M ≥ 1`.
2. This upper bound is asymptotically **VACUOUS**: its density ratio
   `(C * 3^ω * M^(ω - 1)) / M = C * 3^ω * M^(ω - 2) ≥ C * 3^ω > 0` does NOT tend to `0`
   (cannot even recover qualitative Roth's theorem `r_3(M) = o(M)`!), and for `C ≥ 1` it is
   strictly weaker than the trivial bound `r_3(M) ≤ M` for every `M ≥ 1`! -/
theorem atg_behrend_scaling_barrier (Φ : MonotoneTensorInvariant) {C ω : ℝ}
    (hC : 0 < C) (hω : 2 ≤ ω)
    (hΦ : ∀ n : ℕ, Φ.valMM n ≤ C * (n : ℝ) ^ ω) :
    (∀ M : ℕ, 1 ≤ M → (rothNumberNat M : ℝ) ≤ C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) ∧
    (∀ M : ℕ, 1 ≤ M → C * (3 : ℝ) ^ ω ≤ (C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) / (M : ℝ)) ∧
    ¬ Tendsto (fun M : ℕ => (C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) / (M : ℝ)) atTop (nhds 0) ∧
    (1 ≤ C → ∀ M : ℕ, 1 ≤ M → (M : ℝ) < C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) := by
  have h3ω_pos : 0 < (3 : ℝ) ^ ω := Real.rpow_pos_of_pos (by norm_num) ω
  have h3ω_ge9 : 9 ≤ (3 : ℝ) ^ ω := by
    calc (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (3 : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le (by norm_num) hω
  have hupper : ∀ M : ℕ, 1 ≤ M → (rothNumberNat M : ℝ) ≤ C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1) := by
    intro M hM
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h1 := (atg_invariant_roth_upper Φ M).trans (hΦ (3 * M))
    have hmul : ((3 * M : ℕ) : ℝ) ^ ω = (3 : ℝ) ^ ω * (M : ℝ) ^ ω := by
      push_cast
      exact Real.mul_rpow (by norm_num) hM_pos.le
    rw [hmul] at h1
    have hpow_sub : (M : ℝ) ^ ω = (M : ℝ) * (M : ℝ) ^ (ω - 1) := by
      conv_lhs => rw [show ω = 1 + (ω - 1) by ring]
      rw [Real.rpow_add hM_pos, Real.rpow_one]
    rw [hpow_sub] at h1
    have hle : (M : ℝ) * (rothNumberNat M : ℝ) ≤
        (M : ℝ) * (C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) := by linarith
    exact le_of_mul_le_mul_left hle hM_pos
  have hdens : ∀ M : ℕ, 1 ≤ M →
      C * (3 : ℝ) ^ ω ≤ (C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) / (M : ℝ) := by
    intro M hM
    have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < M := by linarith
    have hpow_ge : (M : ℝ) ≤ (M : ℝ) ^ (ω - 1) := by
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ (ω - 1) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
    rw [le_div_iff₀ hM_pos]
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : 0 ≤ C * (3 : ℝ) ^ ω)
    linarith
  have hnot_zero :
      ¬ Tendsto (fun M : ℕ => (C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1)) / (M : ℝ)) atTop (nhds 0) := by
    intro hlim
    have hpos : 0 < C * (3 : ℝ) ^ ω := by positivity
    have hev : ∀ᶠ M : ℕ in atTop, False := by
      filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hpos)] with M hM hlt
      have hge := hdens M hM
      linarith
    exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)
  have htriv : 1 ≤ C → ∀ M : ℕ, 1 ≤ M → (M : ℝ) < C * (3 : ℝ) ^ ω * (M : ℝ) ^ (ω - 1) := by
    intro hC1 M hM
    have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < M := by linarith
    have hpow_ge : (M : ℝ) ≤ (M : ℝ) ^ (ω - 1) := by
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ (ω - 1) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
    have hC3 : 9 ≤ C * (3 : ℝ) ^ ω := by nlinarith
    nlinarith
  exact ⟨hupper, hdens, hnot_zero, htriv⟩

/-- Structural corollary: ANY monotone tensor invariant `Φ` that dominates the bipartite
flattening rank (`(mmFlattening n ℚ).rank ≤ Φ.valMM n`, i.e., `n^2 ≤ Φ.valMM n`) CANNOT
satisfy a sub-quadratic upper bound `Φ(⟨n, n, n⟩) = o(n^2)`. -/
theorem atg_flattening_dominating_invariant_blocked (Φ : MonotoneTensorInvariant)
    (hdom : ∀ n : ℕ, ((mmFlattening n ℚ).rank : ℝ) ≤ Φ.valMM n) :
    (∀ n : ℕ, (n : ℝ) ^ 2 ≤ Φ.valMM n) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        Φ.valMM n ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (1 / 4 : ℝ))) := by
  have hsq : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ Φ.valMM n := by
    intro n
    have h := hdom n
    rw [mm_flattening_rank_eq_sq n ℚ] at h
    simpa [Nat.cast_pow] using h
  refine ⟨hsq, ?_⟩
  rintro ⟨c, hc, hsub⟩
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hsub, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hexp_lt1 : Real.exp (-c * (Real.log n) ^ (1 / 4 : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < c * (Real.log n) ^ (1 / 4 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hlog_pos _)
      linarith
    have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hstrict : (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (1 / 4 : ℝ)) < (n : ℝ) ^ 2 := by
      nlinarith
    linarith [hsq n]
  exact (Filter.eventually_false_iff_eq_bot.mp hev) |> (atTop_neBot.ne)

/-- **Theorem ATG-2b (Sub-Quadratic Invariant ⇒ Constant Quarter Bound):**
Conversely, if there existed a monotone tensor invariant `Φ` satisfying a strictly
sub-quadratic quarter-power upper bound
`Φ(⟨n, n, n⟩) ≤ n^2 * exp(-c * (log n)^(1/4))` eventually,
then **`ConstantQuarterBound` (`s = 1/4`) would hold unconditionally** on Mathlib's
verbatim `rothNumberNat`! -/
theorem atg_subquadratic_invariant_implies_quarter_bound (Φ : MonotoneTensorInvariant)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Φ.valMM n ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (1 / 4 : ℝ))) :
    ConstantQuarterBound := by
  obtain ⟨c, hc, hbound⟩ := h
  refine ⟨c / 2, by positivity, ?_⟩
  have hmul3 : Tendsto (fun M : ℕ => 3 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩
  have hbound3 : ∀ᶠ M : ℕ in atTop,
      Φ.valMM (3 * M) ≤ ((3 * M : ℕ) : ℝ) ^ 2 * Real.exp (-c * (Real.log (3 * M : ℕ)) ^ (1 / 4 : ℝ)) :=
    hmul3.eventually hbound
  have hgrow : Tendsto (fun M : ℕ => (Real.log M) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp QuarterWall.tendsto_log_nat
  filter_upwards [hbound3, eventually_ge_atTop 2,
    hgrow.eventually_ge_atTop (2 * Real.log 9 / c)] with M hM3 hM2 hbig
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlog_mono : Real.log M ≤ Real.log ((3 * M : ℕ) : ℝ) := by
    apply Real.log_le_log hM_pos
    exact_mod_cast (by omega : M ≤ 3 * M)
  have hpow_mono : (Real.log M) ^ (1 / 4 : ℝ) ≤ (Real.log ((3 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hlogM_pos.le hlog_mono (by norm_num)
  have h1 := (atg_invariant_roth_upper Φ M).trans hM3
  have hsq3 : ((3 * M : ℕ) : ℝ) ^ 2 = (M : ℝ) * (9 * (M : ℝ)) := by
    push_cast
    ring
  rw [hsq3] at h1
  have hdiv : (rothNumberNat M : ℝ) ≤
      9 * (M : ℝ) * Real.exp (-c * (Real.log ((3 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by
    have hmul : (M : ℝ) * (rothNumberNat M : ℝ) ≤
        (M : ℝ) * (9 * (M : ℝ) * Real.exp (-c * (Real.log ((3 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) := by
      linarith
    exact le_of_mul_le_mul_left hmul hM_pos
  have hexp_mono : Real.exp (-c * (Real.log ((3 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ≤
      Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hlog9 : Real.log 9 ≤ (c / 2) * (Real.log M) ^ (1 / 4 : ℝ) := by
    have := (div_le_iff₀ hc).mp hbig
    linarith
  have h9_absorb : 9 * Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ)) ≤
      Real.exp (-(c / 2) * (Real.log M) ^ (1 / 4 : ℝ)) := by
    calc 9 * Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ))
        = Real.exp (Real.log 9) * Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ)) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 9 + -c * (Real.log M) ^ (1 / 4 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(c / 2) * (Real.log M) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  calc (rothNumberNat M : ℝ)
      ≤ 9 * (M : ℝ) * Real.exp (-c * (Real.log ((3 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := hdiv
    _ ≤ 9 * (M : ℝ) * Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    _ = (M : ℝ) * (9 * Real.exp (-c * (Real.log M) ^ (1 / 4 : ℝ))) := by ring
    _ ≤ (M : ℝ) * Real.exp (-(c / 2) * (Real.log M) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h9_absorb hM_pos.le

end QuarterWall.ATGBridge
