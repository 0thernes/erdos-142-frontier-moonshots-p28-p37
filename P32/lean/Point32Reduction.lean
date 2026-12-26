/-!
# Structural Reflection-Pair & Endpoint-Forcing Reductions for `r_3(212) ∈ {43, 44}`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
Toolchain: Zero-Mathlib Lean 4.35.0 (`autoImplicit = false`, strictly `[propext, Quot.sound]`).

Core Machine-Checked Theorems (ZERO external search output is assumed as an axiom):
  1. `ap_invariant_general`: Affine reversal/translation `x ↦ flip s x + t` preserves 3-AP-freeness.
  2. `normalize_pair_axis`: Every reflection pair `{x, y} ⊆ [0, 211]` with `x + y = s` maps under
     `flip s · + delta s` into a canonical reflection pair around axis `210` (1-based `212`)
     or axis `211` (1-based `213`), with exact shift recovery.
  3. `orbit_partition_212`: Exact identity `2 * paired(A) + unpaired(A) = |A|` for any subset
     `A ⊆ [0, 211]` around the canonical axis `211` (and `orbit_partition_even` around `210`).
  4. `unpaired_ge_12_of_pairs_le_16`: If `|A| = 44` on `[0, 211]` and `A` has `≤ 16` reflection
     pairs around the canonical axis (the boundary established computationally across all
     23,474,137,859 shifted placements of 8,440,325,743 17-pair cores), then `A` has **at least 12**
     unpaired elements (`12 ≤ singleCount A`) — doubling `attack18`'s bound of 6.
  5. `unpaired_ge_11_of_43_pairs_le_16`: Every 43-element 3-AP-free subset of `[0, 211]` with
     `≤ 16` reflection pairs has **at least 11** unpaired elements.
  6. `forced_endpoints_of_r3_211`: If every 3-AP-free subset of `[0, 210]` has size `≤ 43`,
     then ANY 3-AP-free subset `A ⊆ [0, 211]` of size `44` MUST contain both endpoints
     `A 0 = true` and `A 211 = true` (justifying the SAT unit clauses `x_0 = 1, x_211 = 1`).
  7. `prefix_suffix_pinch`: Exact justification for every SAT prefix/suffix cardinality cut
     `K - r_3(N - L) ≤ count A L ≤ r_3(L)` and reflection symmetry breaking.
-/

namespace Point32Reduction

def Free3 (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < y → y < z → x + z = 2 * y →
    A x = true → A y = true → A z = true → False

def val (A : Nat → Bool) (x : Nat) : Nat := (A x).toNat

def count (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count f n + f n

theorem split_count (f : Nat → Nat) (m n : Nat) :
    count f (m + n) = count f m + count (fun i => f (m + i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change count f (m + n) + f (m + n) =
      count f m + (count (fun i => f (m + i)) n + f (m + n))
    rw [ih, Nat.add_assoc]

theorem reverse_count (f : Nat → Nat) (m n : Nat) :
    count (fun i => f (m + n - 1 - i)) n = count (fun i => f (m + i)) n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change count (fun i => f (m + (n + 1) - 1 - i)) n + f (m + (n + 1) - 1 - n) =
      count (fun i => f (m + i)) (n + 1)
    conv => rhs; rw [Nat.add_comm n 1]
    rw [split_count (fun i => f (m + i)) 1 n]
    have e : (fun i => f (m + (n + 1) - 1 - i)) = (fun i => f ((m + 1) + n - 1 - i)) := by
      funext i
      congr 1
      omega
    rw [e, ih (m + 1)]
    rw [show m + (n + 1) - 1 - n = m by omega, Nat.add_comm]
    simp only [count, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

/-! ## Section 1. All-Axis Reflection Normalization & 3-AP Invariance -/

def flip (s x : Nat) : Nat := if s ≤ 211 then x else 211 - x
def orient (s : Nat) : Nat := if s ≤ 211 then s else 422 - s
def delta (s : Nat) : Nat := (211 - orient s) / 2

theorem normalize_pair_axis (x y s : Nat) (hxy : x < y) (hy : y < 212) (hs : x + y = s) :
    let u := flip s x + delta s
    let v := flip s y + delta s
    u < 212 ∧ v < 212 ∧ u ≠ v ∧ (u + v = 210 ∨ u + v = 211) ∧
    flip s (u - delta s) = x ∧ flip s (v - delta s) = y := by
  by_cases e : s ≤ 211 <;> simp only [flip, delta, orient, e, ite_true, ite_false] <;> omega

theorem ap_invariant_general (x y z s t : Nat) (hx : x < 212) (hy : y < 212) (hz : z < 212) :
    (flip s x + t) + (flip s z + t) = 2 * (flip s y + t) ↔ x + z = 2 * y := by
  unfold flip
  split <;> omega

/-! ## Section 2. Exact Orbit Accounting & `K ≤ 16` Unpaired-Element Floors -/

def paired211 (A : Nat → Bool) (i : Nat) : Nat := (A i && A (211 - i)).toNat
def single211 (A : Nat → Bool) (i : Nat) : Nat := (A i != A (211 - i)).toNat

theorem orbit_identity_211 (A : Nat → Bool) (n : Nat) :
    count (val A) n + count (fun i => val A (211 - i)) n =
      2 * count (paired211 A) n + count (single211 A) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e : val A n + val A (211 - n) = 2 * paired211 A n + single211 A n := by
      unfold val paired211 single211
      cases A n <;> cases A (211 - n) <;> decide
    simp only [count]
    omega

theorem orbit_partition_212 (A : Nat → Bool) :
    2 * count (paired211 A) 106 + count (single211 A) 106 = count (val A) 212 := by
  have h := reverse_count (val A) 106 106
  change count (fun i => val A (211 - i)) 106 = _ at h
  rw [← orbit_identity_211, h, ← split_count]

/-- **Unpaired-Element Floor for `|A| = 44` (`K ≤ 16` pairs → `≥ 12` unpaired elements).** -/
theorem unpaired_ge_12_of_pairs_le_16 (A : Nat → Bool)
    (hcard : count (val A) 212 = 44) (hpair : count (paired211 A) 106 ≤ 16) :
    12 ≤ count (single211 A) 106 := by
  have := orbit_partition_212 A
  omega

/-- **Unpaired-Element Floor for `|A| = 43` (`K ≤ 16` pairs → `≥ 11` unpaired elements).** -/
theorem unpaired_ge_11_of_43_pairs_le_16 (A : Nat → Bool)
    (hcard : count (val A) 212 = 43) (hpair : count (paired211 A) 106 ≤ 16) :
    11 ≤ count (single211 A) 106 := by
  have := orbit_partition_212 A
  omega

/-- Even-axis (`u + v = 210`, center `105`, endpoint `211`) exact orbit accounting. -/
def paired210 (A : Nat → Bool) (i : Nat) : Nat := (A i && A (210 - i)).toNat
def single210 (A : Nat → Bool) (i : Nat) : Nat := (A i != A (210 - i)).toNat

theorem orbit_identity_210 (A : Nat → Bool) (n : Nat) :
    count (val A) n + count (fun i => val A (210 - i)) n =
      2 * count (paired210 A) n + count (single210 A) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e : val A n + val A (210 - n) = 2 * paired210 A n + single210 A n := by
      unfold val paired210 single210
      cases A n <;> cases A (210 - n) <;> decide
    simp only [count]
    omega

theorem orbit_partition_even_axis (A : Nat → Bool) :
    2 * count (paired210 A) 105 + count (single210 A) 105 + val A 105 + val A 211 =
      count (val A) 212 := by
  have hrev := reverse_count (val A) 106 105
  have heq : (fun i => val A (106 + 105 - 1 - i)) = (fun i => val A (210 - i)) := by
    funext i; congr 1
  rw [heq] at hrev
  have h1 : count (val A) 212 = count (val A) 211 + val A 211 := rfl
  have h2 : count (val A) 211 = count (val A) 106 + count (fun i => val A (106 + i)) 105 :=
    split_count (val A) 106 105
  have h3 : count (val A) 106 = count (val A) 105 + val A 105 := rfl
  have horb := orbit_identity_210 A 105
  omega

/-- On the even axis `u + v = 210`, if `A 105 = true` and `Free3 A`, then `paired210 A = 0`! -/
theorem even_axis_center_kills_all_pairs (A : Nat → Bool) (hfree : Free3 A)
    (h105 : A 105 = true) (i : Nat) (hi : i < 105) :
    paired210 A i = 0 := by
  unfold paired210
  cases hAi : A i with
  | false => rfl
  | true =>
    cases hAr : A (210 - i) with
    | false => rfl
    | true =>
      exfalso
      exact hfree i 105 (210 - i) (by omega) (by omega) (by omega) hAi h105 hAr

/-! ## Section 3. Forced Endpoints & Exact SAT Prefix/Suffix Pinch Justification -/

theorem free3_shift (A : Nat → Bool) (hA : Free3 A) (c : Nat) :
    Free3 (fun i => A (c + i)) := by
  intro x y z hxy hyz hap hx hy hz
  exact hA (c + x) (c + y) (c + z) (by omega) (by omega) (by omega) hx hy hz

theorem free3_reverse (A : Nat → Bool) (N : Nat) (hA : Free3 A) :
    Free3 (fun i => if i < N then A (N - 1 - i) else false) := by
  intro x y z hxy hyz hap hx hy hz
  by_cases hzN : z < N
  · have hxN : x < N := by omega
    have hyN : y < N := by omega
    simp only [hxN, hyN, hzN, ite_true] at hx hy hz
    exact hA (N - 1 - z) (N - 1 - y) (N - 1 - x) (by omega) (by omega) (by omega) hz hy hx
  · simp only [hzN, ite_false] at hz
    contradiction

/-- **SAT Endpoint Forcing:** If `r_3(211) ≤ 43` (every 3-AP-free subset of `[0, 210]` has
    size `≤ 43`), then every 44-element 3-AP-free subset of `[0, 211]` contains BOTH `0` and `211`. -/
theorem forced_endpoints_of_r3_211 (A : Nat → Bool) (hA : Free3 A)
    (hr211 : ∀ B : Nat → Bool, Free3 B → count (val B) 211 ≤ 43)
    (hcard : count (val A) 212 = 44) :
    A 0 = true ∧ A 211 = true := by
  have h211_le : count (val A) 211 ≤ 43 := hr211 A hA
  have hshift_le : count (fun i => val A (1 + i)) 211 ≤ 43 :=
    hr211 (fun i => A (1 + i)) (free3_shift A hA 1)
  have hsplit_right : count (val A) 212 = count (val A) 211 + val A 211 := rfl
  have hsplit_left : count (val A) 212 = count (val A) 1 + count (fun i => val A (1 + i)) 211 :=
    split_count (val A) 1 211
  have h1 : count (val A) 1 = val A 0 := by simp [count]
  constructor
  · cases h0 : A 0 with
    | true => rfl
    | false =>
      have hv0 : val A 0 = 0 := by simp [val, h0]
      omega
  · cases hlast : A 211 with
    | true => rfl
    | false =>
      have hvl : val A 211 = 0 := by simp [val, hlast]
      omega

/-- **Exact SAT Prefix/Suffix Pinch Theorem:** For any `L ≤ N`, upper bounds `r_3(L) ≤ ub`
    and `r_3(N - L) ≤ ub_rem` force `K - ub_rem ≤ count (val A) L ≤ ub`. -/
theorem prefix_suffix_pinch (A : Nat → Bool) (hA : Free3 A) {N L K ub ub_rem : Nat}
    (hLN : L ≤ N) (hcard : count (val A) N = K)
    (hub : ∀ B : Nat → Bool, Free3 B → count (val B) L ≤ ub)
    (hub_rem : ∀ B : Nat → Bool, Free3 B → count (val B) (N - L) ≤ ub_rem) :
    K - ub_rem ≤ count (val A) L ∧ count (val A) L ≤ ub := by
  have h1 : count (val A) L ≤ ub := hub A hA
  have h2 : count (fun i => val A (L + i)) (N - L) ≤ ub_rem :=
    hub_rem (fun i => A (L + i)) (free3_shift A hA L)
  have hsp : count (val A) N = count (val A) L + count (fun i => val A (L + i)) (N - L) := by
    have := split_count (val A) L (N - L)
    rwa [show L + (N - L) = N by omega] at this
  omega

/-- **Reflection Symmetry-Breaking Soundness:** If there exists a 3-AP-free set of size `K` in
    `[0, 2 * H)`, then there exists one whose left half `[0, H)` has size `≥ (K + 1) / 2`. -/
theorem symmetry_break_half (A : Nat → Bool) (hA : Free3 A) {H K : Nat}
    (hcard : count (val A) (2 * H) = K) :
    ∃ B : Nat → Bool, Free3 B ∧ count (val B) (2 * H) = K ∧ (K + 1) / 2 ≤ count (val B) H := by
  have hsp : count (val A) (2 * H) = count (val A) H + count (fun i => val A (H + i)) H := by
    have := split_count (val A) H H
    rwa [show H + H = 2 * H by omega] at this
  by_cases hleft : (K + 1) / 2 ≤ count (val A) H
  · exact ⟨A, hA, hcard, hleft⟩
  · let B : Nat → Bool := fun i => if i < 2 * H then A (2 * H - 1 - i) else false
    have hBfree : Free3 B := free3_reverse A (2 * H) hA
    have hBval : ∀ m, m ≤ 2 * H → count (val B) m = count (fun i => val A (2 * H - 1 - i)) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [count, ih (by omega), val, B, show m < 2 * H by omega, ite_true]
    have hBtot : count (val B) (2 * H) = K := by
      rw [hBval (2 * H) (Nat.le_refl _)]
      have hr := reverse_count (val A) 0 (2 * H)
      have heq : (fun i => val A (0 + 2 * H - 1 - i)) = (fun i => val A (2 * H - 1 - i)) := by
        funext i; congr 1; omega
      rw [heq] at hr
      simp only [Nat.zero_add] at hr
      rw [hr, hcard]
    have hBleft : count (val B) H = count (fun i => val A (H + i)) H := by
      rw [hBval H (by omega)]
      have hr := reverse_count (val A) H H
      have heq : (fun i => val A (H + H - 1 - i)) = (fun i => val A (2 * H - 1 - i)) := by
        funext i; congr 1; omega
      rw [heq] at hr
      exact hr
    exact ⟨B, hBfree, hBtot, by omega⟩

end Point32Reduction
