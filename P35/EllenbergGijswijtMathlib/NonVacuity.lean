import EllenbergGijswijtMathlib.ATGBridge

/-!
# Concrete Cap-Set and ATG Non-Vacuity Witnesses

This file proves non-vacuity of `IsCapSet`, `IsThreeAPFree`, `IsNatThreeAPFree`,
`triangleTensor`, and the Ellenberg–Gijswijt / ATG bounds via explicit finite witnesses
without using `native_decide`:

* Optimal cap sets in `(Fin n → ZMod 3)` for `n = 0, 1, 2, 3, 4` of exact sizes
  `1, 2, 4, 9, 20`, matching the known exact cap-set maxima (including the Pellegrino
  20-cap in `F_3^4` proved purely algebraically).
* Concrete matching against `capset_upper_2755105`, `capset_upper_three_mul_2756`,
  and `(2.756 : ℝ)^n` for `n = 0, 1, 2, 3, 4`.
* Concrete Salem–Spencer 3-AP-free witness `B = {0, 1, 3, 4} ⊆ Finset.range 5`
  instantiating ATG Lemma 4.3 (`20 ≤ sliceRank (triangleTensor (K := ℚ) 15 15 15)`).
-/

namespace EllenbergGijswijt

open Finset

section SmallZMod3Helpers

private lemma zmod3_01_sum_zero {a b c : ZMod 3}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hsum : a + b + c = 0) : a = b ∧ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    (try exact ⟨rfl, rfl⟩) <;> (exfalso; revert hsum; decide)

private lemma zmod3_12_sum_zero {a b c : ZMod 3}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hsum : a + b + c = 0) : a = b ∧ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    (try exact ⟨rfl, rfl⟩) <;> (exfalso; revert hsum; decide)

private lemma zmod3_quad_cap :
    ∀ a₁ a₂ b₁ b₂ : ZMod 3,
      (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + ((-(a₁ + a₂)) ^ 2 + (-(b₁ + b₂)) ^ 2) = 0 →
      a₁ = a₂ ∧ b₁ = b₂ := by
  decide

private lemma zmod3_quad_cap_full {a₁ a₂ a₃ b₁ b₂ b₃ : ZMod 3}
    (ha : a₁ + a₂ + a₃ = 0) (hb : b₁ + b₂ + b₃ = 0)
    (hq : (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) = 0) :
    a₁ = a₂ ∧ a₂ = a₃ ∧ b₁ = b₂ ∧ b₂ = b₃ := by
  have ha3 : a₃ = -(a₁ + a₂) := by
    calc a₃ = (a₁ + a₂ + a₃) - (a₁ + a₂) := by ring
      _ = 0 - (a₁ + a₂) := by rw [ha]
      _ = -(a₁ + a₂) := by ring
  have hb3 : b₃ = -(b₁ + b₂) := by
    calc b₃ = (b₁ + b₂ + b₃) - (b₁ + b₂) := by ring
      _ = 0 - (b₁ + b₂) := by rw [hb]
      _ = -(b₁ + b₂) := by ring
  subst ha3 hb3
  have ⟨h1, h2⟩ := zmod3_quad_cap a₁ a₂ b₁ b₂ hq
  subst h1 h2
  have hdouble : ∀ t : ZMod 3, t = -(t + t) := by decide
  exact ⟨rfl, hdouble a₁, rfl, hdouble b₁⟩

end SmallZMod3Helpers

section CapSetWitnesses

/-- Optimal cap set of size `1` in `F_3^0`. -/
def capSet0 : Finset (Fin 0 → ZMod 3) := {Fin.elim0}

theorem capSet0_card : capSet0.card = 1 := rfl

theorem capSet0_isCapSet : IsCapSet capSet0 := by
  intro x _ y _ z _ _
  exact ⟨Subsingleton.elim x y, Subsingleton.elim y z⟩

/-- Optimal cap set of size `2` in `F_3^1`. -/
def capSet1 : Finset (Fin 1 → ZMod 3) := {![0], ![1]}

theorem capSet1_card : capSet1.card = 2 := by
  rw [capSet1, Finset.card_pair]
  intro h
  have : (0 : ZMod 3) = 1 := congrFun h 0
  revert this; decide

theorem capSet1_isCapSet : IsCapSet capSet1 := by
  intro x hx y hy z hz hsum
  have hmem : ∀ v ∈ capSet1, v 0 = 0 ∨ v 0 = 1 := by
    intro v hv
    simp only [capSet1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  have h0 : x 0 + y 0 + z 0 = 0 := congrFun hsum 0
  have ⟨hxy0, hyz0⟩ := zmod3_01_sum_zero (hmem x hx) (hmem y hy) (hmem z hz) h0
  constructor
  · ext i; fin_cases i; exact hxy0
  · ext i; fin_cases i; exact hyz0

/-- Optimal cap set of size `4` in `F_3^2`: `{0, 1}^2`. -/
def capSet2 : Finset (Fin 2 → ZMod 3) :=
  {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

theorem capSet2_card : capSet2.card = 4 := by
  unfold capSet2
  have h1 : (![0, 0] : Fin 2 → ZMod 3) ∉ ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrFun h 1; revert this; decide
    · have := congrFun h 0; revert this; decide
    · have := congrFun h 0; revert this; decide
  have h2 : (![0, 1] : Fin 2 → ZMod 3) ∉ ({![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrFun h 0; revert this; decide
    · have := congrFun h 0; revert this; decide
  have h3 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![1, 1] := by
    intro h; have := congrFun h 1; revert this; decide
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]

theorem capSet2_isCapSet : IsCapSet capSet2 := by
  intro x hx y hy z hz hsum
  have hmem : ∀ v ∈ capSet2, ∀ i : Fin 2, v i = 0 ∨ v i = 1 := by
    intro v hv i
    simp only [capSet2, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
  have hcoord : ∀ i : Fin 2, x i = y i ∧ y i = z i := fun i =>
    zmod3_01_sum_zero (hmem x hx i) (hmem y hy i) (hmem z hz i) (congrFun hsum i)
  exact ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2⟩

/-- Paraboloid embedding `ZMod 3 × ZMod 3 ↪ (Fin 3 → ZMod 3)`. -/
def paraboloid3 (p : ZMod 3 × ZMod 3) : Fin 3 → ZMod 3 :=
  ![p.1, p.2, p.1 ^ 2 + p.2 ^ 2]

lemma paraboloid3_injective : Function.Injective paraboloid3 := by
  intro p q h
  have h0 : p.1 = q.1 := congrFun h 0
  have h1 : p.2 = q.2 := congrFun h 1
  exact Prod.ext h0 h1

/-- Optimal cap set of size `9` in `F_3^3`: the affine paraboloid `{(a, b, a^2 + b^2)}`. -/
def capSet3 : Finset (Fin 3 → ZMod 3) :=
  (Finset.univ : Finset (ZMod 3 × ZMod 3)).image paraboloid3

theorem capSet3_card : capSet3.card = 9 := by
  unfold capSet3
  rw [Finset.card_image_of_injective _ paraboloid3_injective, Finset.card_univ,
    Fintype.card_prod, ZMod.card]

theorem capSet3_isCapSet : IsCapSet capSet3 := by
  intro x hx y hy z hz hsum
  simp only [capSet3, Finset.mem_image, Finset.mem_univ, true_and] at hx hy hz
  rcases hx with ⟨⟨a₁, b₁⟩, rfl⟩
  rcases hy with ⟨⟨a₂, b₂⟩, rfl⟩
  rcases hz with ⟨⟨a₃, b₃⟩, rfl⟩
  have h0 : a₁ + a₂ + a₃ = 0 := congrFun hsum 0
  have h1 : b₁ + b₂ + b₃ = 0 := congrFun hsum 1
  have h2 : (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) = 0 := congrFun hsum 2
  have ⟨ha12, ha23, hb12, hb23⟩ := zmod3_quad_cap_full h0 h1 h2
  subst ha12 ha23 hb12 hb23
  exact ⟨rfl, rfl⟩

/-- Upper paraboloid layer (`x₃ = 1`) of the Pellegrino 20-cap in `F_3^4`. -/
def cap4Layer1Fn (p : ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 :=
  ![p.1, p.2, p.1 ^ 2 + p.2 ^ 2, 1]

/-- Lower reflected paraboloid layer (`x₃ = 2`) of the Pellegrino 20-cap in `F_3^4`. -/
def cap4Layer2Fn (p : ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 :=
  ![p.1, p.2, -(p.1 ^ 2 + p.2 ^ 2), 2]

lemma cap4Layer1Fn_injective : Function.Injective cap4Layer1Fn := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

lemma cap4Layer2Fn_injective : Function.Injective cap4Layer2Fn := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

def cap4Layer1 : Finset (Fin 4 → ZMod 3) :=
  (Finset.univ : Finset (ZMod 3 × ZMod 3)).image cap4Layer1Fn

def cap4Layer2 : Finset (Fin 4 → ZMod 3) :=
  (Finset.univ : Finset (ZMod 3 × ZMod 3)).image cap4Layer2Fn

def cap4Layer0 : Finset (Fin 4 → ZMod 3) :=
  {![0, 0, 1, 0], ![0, 0, 2, 0]}

/-- **Pellegrino's optimal cap set of size `20` in `F_3^4`**:
`{(a, b, a^2+b^2, 1)} ∪ {(a, b, -(a^2+b^2), 2)} ∪ {(0,0,1,0), (0,0,2,0)}`. -/
def capSet4 : Finset (Fin 4 → ZMod 3) :=
  (cap4Layer1 ∪ cap4Layer2) ∪ cap4Layer0

theorem capSet4_card : capSet4.card = 20 := by
  have hc1 : cap4Layer1.card = 9 := by
    unfold cap4Layer1
    rw [Finset.card_image_of_injective _ cap4Layer1Fn_injective, Finset.card_univ,
      Fintype.card_prod, ZMod.card]
  have hc2 : cap4Layer2.card = 9 := by
    unfold cap4Layer2
    rw [Finset.card_image_of_injective _ cap4Layer2Fn_injective, Finset.card_univ,
      Fintype.card_prod, ZMod.card]
  have hc0 : cap4Layer0.card = 2 := by
    unfold cap4Layer0
    rw [Finset.card_pair]
    intro h
    have : (1 : ZMod 3) = 2 := congrFun h 2
    revert this; decide
  have hdisj12 : Disjoint cap4Layer1 cap4Layer2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [cap4Layer1, cap4Layer2, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
    rcases hv1 with ⟨p, rfl⟩
    rcases hv2 with ⟨q, hq⟩
    have : (2 : ZMod 3) = 1 := congrFun hq 3
    revert this; decide
  have hdisj12_0 : Disjoint (cap4Layer1 ∪ cap4Layer2) cap4Layer0 := by
    rw [Finset.disjoint_left]
    intro v hv12 hv0
    simp only [Finset.mem_union, cap4Layer1, cap4Layer2, cap4Layer0, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hv12 hv0
    rcases hv12 with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rcases hv0 with h | h <;> (have hc : (1 : ZMod 3) = 0 := congrFun h 3; revert hc; decide)
    · rcases hv0 with h | h <;> (have hc : (2 : ZMod 3) = 0 := congrFun h 3; revert hc; decide)
  unfold capSet4
  rw [Finset.card_union_of_disjoint hdisj12_0, Finset.card_union_of_disjoint hdisj12,
    hc1, hc2, hc0]

private lemma capSet4_no_mixed_line
    {u v w : Fin 4 → ZMod 3}
    (hu : u ∈ cap4Layer1) (hv : v ∈ cap4Layer2) (hw : w ∈ cap4Layer0)
    (hsum : u + v + w = 0) : False := by
  simp only [cap4Layer1, cap4Layer2, cap4Layer0, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with ⟨⟨a₁, b₁⟩, rfl⟩
  rcases hv with ⟨⟨a₂, b₂⟩, rfl⟩
  have h0 : a₁ + a₂ + w 0 = 0 := congrFun hsum 0
  have h1 : b₁ + b₂ + w 1 = 0 := congrFun hsum 1
  have h2 : (a₁ ^ 2 + b₁ ^ 2) + -(a₂ ^ 2 + b₂ ^ 2) + w 2 = 0 := congrFun hsum 2
  rcases hw with rfl | rfl
  · have ha : a₂ = -a₁ := by
      have : a₁ + a₂ = 0 := by simpa using h0
      calc a₂ = (a₁ + a₂) - a₁ := by ring
        _ = 0 - a₁ := by rw [this]
        _ = -a₁ := by ring
    have hb : b₂ = -b₁ := by
      have : b₁ + b₂ = 0 := by simpa using h1
      calc b₂ = (b₁ + b₂) - b₁ := by ring
        _ = 0 - b₁ := by rw [this]
        _ = -b₁ := by ring
    subst ha hb
    simp at h2
  · have ha : a₂ = -a₁ := by
      have : a₁ + a₂ = 0 := by simpa using h0
      calc a₂ = (a₁ + a₂) - a₁ := by ring
        _ = 0 - a₁ := by rw [this]
        _ = -a₁ := by ring
    have hb : b₂ = -b₁ := by
      have : b₁ + b₂ = 0 := by simpa using h1
      calc b₂ = (b₁ + b₂) - b₁ := by ring
        _ = 0 - b₁ := by rw [this]
        _ = -b₁ := by ring
    subst ha hb
    simp at h2
    revert h2; decide

/-- Purely algebraic verification that Pellegrino's 20-element set is a cap set in `F_3^4`. -/
theorem capSet4_isCapSet : IsCapSet capSet4 := by
  intro x hx y hy z hz hsum
  have h3 : x 3 + y 3 + z 3 = 0 := congrFun hsum 3
  have hmem_layer : ∀ v ∈ capSet4,
      (v ∈ cap4Layer1 ∧ v 3 = 1) ∨ (v ∈ cap4Layer2 ∧ v 3 = 2) ∨ (v ∈ cap4Layer0 ∧ v 3 = 0) := by
    intro v hv
    simp only [capSet4, Finset.mem_union] at hv
    rcases hv with (hv1 | hv2) | hv0
    · left
      refine ⟨hv1, ?_⟩
      simp only [cap4Layer1, Finset.mem_image, Finset.mem_univ, true_and] at hv1
      rcases hv1 with ⟨p, rfl⟩; rfl
    · right; left
      refine ⟨hv2, ?_⟩
      simp only [cap4Layer2, Finset.mem_image, Finset.mem_univ, true_and] at hv2
      rcases hv2 with ⟨p, rfl⟩; rfl
    · right; right
      refine ⟨hv0, ?_⟩
      simp only [cap4Layer0, Finset.mem_insert, Finset.mem_singleton] at hv0
      rcases hv0 with rfl | rfl <;> rfl
  rcases hmem_layer x hx with ⟨hx1, hx3⟩ | ⟨hx2, hx3⟩ | ⟨hx0, hx3⟩ <;>
  rcases hmem_layer y hy with ⟨hy1, hy3⟩ | ⟨hy2, hy3⟩ | ⟨hy0, hy3⟩ <;>
  rcases hmem_layer z hz with ⟨hz1, hz3⟩ | ⟨hz2, hz3⟩ | ⟨hz0, hz3⟩
  -- Same layer: (1,1,1)
  · simp only [cap4Layer1, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hy1 hz1
    rcases hx1 with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases hy1 with ⟨⟨a₂, b₂⟩, rfl⟩
    rcases hz1 with ⟨⟨a₃, b₃⟩, rfl⟩
    have ⟨ha12, ha23, hb12, hb23⟩ := zmod3_quad_cap_full
      (congrFun hsum 0) (congrFun hsum 1) (congrFun hsum 2)
    subst ha12 ha23 hb12 hb23
    exact ⟨rfl, rfl⟩
  -- Invalid 4th-coordinate sums: (1,1,2), (1,1,0), (1,2,1), (1,2,2)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (1,2,0)
  · exact (capSet4_no_mixed_line hx1 hy2 hz0 hsum).elim
  -- Invalid (1,0,1)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (1,0,2)
  · exact (capSet4_no_mixed_line hx1 hz2 hy0 (by rw [← hsum]; abel)).elim
  -- Invalid (1,0,0), (2,1,1), (2,1,2)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (2,1,0)
  · exact (capSet4_no_mixed_line hy1 hx2 hz0 (by rw [← hsum]; abel)).elim
  -- Invalid (2,2,1)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Same layer: (2,2,2)
  · simp only [cap4Layer2, Finset.mem_image, Finset.mem_univ, true_and] at hx2 hy2 hz2
    rcases hx2 with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases hy2 with ⟨⟨a₂, b₂⟩, rfl⟩
    rcases hz2 with ⟨⟨a₃, b₃⟩, rfl⟩
    have hqneg : -(a₁ ^ 2 + b₁ ^ 2) + -(a₂ ^ 2 + b₂ ^ 2) + -(a₃ ^ 2 + b₃ ^ 2) = 0 := congrFun hsum 2
    have hq : (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) = 0 := by
      calc (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2)
          = -(-(a₁ ^ 2 + b₁ ^ 2) + -(a₂ ^ 2 + b₂ ^ 2) + -(a₃ ^ 2 + b₃ ^ 2)) := by ring
        _ = -0 := by rw [hqneg]
        _ = 0 := by simp
    have ⟨ha12, ha23, hb12, hb23⟩ := zmod3_quad_cap_full
      (congrFun hsum 0) (congrFun hsum 1) hq
    subst ha12 ha23 hb12 hb23
    exact ⟨rfl, rfl⟩
  -- Invalid (2,2,0)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (2,0,1)
  · exact (capSet4_no_mixed_line hz1 hx2 hy0 (by rw [← hsum]; abel)).elim
  -- Invalid (2,0,2), (2,0,0), (0,1,1)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (0,1,2)
  · exact (capSet4_no_mixed_line hy1 hz2 hx0 (by rw [← hsum]; abel)).elim
  -- Invalid (0,1,0)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Mixed (0,2,1)
  · exact (capSet4_no_mixed_line hz1 hy2 hx0 (by rw [← hsum]; abel)).elim
  -- Invalid (0,2,2), (0,2,0), (0,0,1), (0,0,2)
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  · rw [hx3, hy3, hz3] at h3; exfalso; revert h3; decide
  -- Same layer: (0,0,0)
  · simp only [cap4Layer0, Finset.mem_insert, Finset.mem_singleton] at hx0 hy0 hz0
    have hmem0 : ∀ v : Fin 4 → ZMod 3, v = ![0, 0, 1, 0] ∨ v = ![0, 0, 2, 0] →
        v 2 = 1 ∨ v 2 = 2 := by
      rintro v (rfl | rfl) <;> simp
    have ⟨hxy2, hyz2⟩ := zmod3_12_sum_zero (hmem0 x hx0) (hmem0 y hy0) (hmem0 z hz0) (congrFun hsum 2)
    rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl <;> rcases hz0 with rfl | rfl <;>
      (try exact ⟨rfl, rfl⟩) <;> (exfalso; revert hxy2 hyz2; decide)

/-- Non-vacuity summary: concrete cap sets of sizes `1, 2, 4, 9, 20` satisfy `IsCapSet`
and lie strictly within `(2.756 : ℝ)^n` for `n = 0, 1, 2, 3, 4`. -/
theorem capSet_small_nonvacuity :
    (IsCapSet capSet0 ∧ (capSet0.card : ℝ) = 1 ∧ (capSet0.card : ℝ) ≤ (2.756 : ℝ) ^ 0) ∧
    (IsCapSet capSet1 ∧ (capSet1.card : ℝ) = 2 ∧ (capSet1.card : ℝ) ≤ (2.756 : ℝ) ^ 1) ∧
    (IsCapSet capSet2 ∧ (capSet2.card : ℝ) = 4 ∧ (capSet2.card : ℝ) ≤ (2.756 : ℝ) ^ 2) ∧
    (IsCapSet capSet3 ∧ (capSet3.card : ℝ) = 9 ∧ (capSet3.card : ℝ) ≤ (2.756 : ℝ) ^ 3) ∧
    (IsCapSet capSet4 ∧ (capSet4.card : ℝ) = 20 ∧ (capSet4.card : ℝ) ≤ (2.756 : ℝ) ^ 4) := by
  refine ⟨⟨capSet0_isCapSet, ?_, ?_⟩, ⟨capSet1_isCapSet, ?_, ?_⟩,
          ⟨capSet2_isCapSet, ?_, ?_⟩, ⟨capSet3_isCapSet, ?_, ?_⟩,
          ⟨capSet4_isCapSet, ?_, ?_⟩⟩
  · rw [capSet0_card]; norm_num
  · rw [capSet0_card]; norm_num
  · rw [capSet1_card]; norm_num
  · rw [capSet1_card]; norm_num
  · rw [capSet2_card]; norm_num
  · rw [capSet2_card]; norm_num
  · rw [capSet3_card]; norm_num
  · rw [capSet3_card]; norm_num
  · rw [capSet4_card]; norm_num
  · rw [capSet4_card]; norm_num

end CapSetWitnesses

section ATGNonVacuity

/-- Concrete 3-AP-free witness `B = {0, 1, 3, 4} ⊆ {0, 1, 2, 3, 4}` of size `4 = rothNumberNat 5`. -/
def behrendWitness5 : Finset ℕ := {0, 1, 3, 4}

theorem behrendWitness5_card : behrendWitness5.card = 4 := by decide

theorem behrendWitness5_subset : behrendWitness5 ⊆ Finset.range 5 := by decide

theorem behrendWitness5_isThreeAPFree : IsNatThreeAPFree behrendWitness5 := by
  intro x hx y hy z hz heq
  simp only [behrendWitness5, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl | rfl <;> omega

/-- Concrete non-vacuous instantiation of ATG Lemma 4.3 over `ℚ` at `M = 5`:
`20 ≤ sliceRank (triangleTensor (K := ℚ) 15 15 15)`. -/
theorem atg_nonvacuity_M5 :
    20 ≤ sliceRank (triangleTensor (K := ℚ) 15 15 15) := by
  have h := atg_behrend_prod_lower_bound (K := ℚ) 5 behrendWitness5
    behrendWitness5_subset behrendWitness5_isThreeAPFree
  rw [behrendWitness5_card] at h
  simpa using h

end ATGNonVacuity

end EllenbergGijswijt
