import ZeroGapDoubling160.Profile160Lifts

/-!
# Constructive Roth Upper Bounds (`r_3(21) ≤ 9`), Universal Stanley Closure for `F160_137`,
# and the Asymmetric Mod-3 Lift Theorem for 3-AP-Free Sets

Zero-Mathlib, zero-`Classical.choice`, zero-`sorry`, zero-`native_decide` (`[propext, Quot.sound]`).
-/

namespace ZeroGapDoubling160
set_option maxRecDepth 200000

def Free3 (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → S a = true → S (a + d) = true → S (a + 2 * d) = true → False

/-- Count of elements of `S` in `[0, n)`. -/
def countBool (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool S n + if S n then 1 else 0

theorem countBool_le (S : Nat → Bool) (n : Nat) : countBool S n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold countBool
    cases S n <;> simp <;> omega

theorem countBool_add (S : Nat → Bool) (a b : Nat) :
    countBool S (a + b) = countBool S a + countBool (fun x => S (a + x)) b := by
  induction b with
  | zero => simp [countBool]
  | succ b ih =>
    rw [Nat.add_succ, countBool, ih, countBool, Nat.add_assoc]

theorem free3_shift {S : Nat → Bool} (hS : Free3 S) (a : Nat) : Free3 (fun x => S (a + x)) := by
  intro x d hd h0 h1 h2
  apply hS (a + x) d hd h0
  · simpa only [Nat.add_assoc] using h1
  · simpa only [Nat.add_assoc] using h2



theorem countBool_mono {S : Nat → Bool} {a b : Nat} (h : a ≤ b) :
    countBool S a ≤ countBool S b := by
  have hadd := countBool_add S a (b - a)
  rw [show a + (b - a) = b by omega] at hadd
  omega

/-! ### Certified Branch-and-Bound Tree Checker (Zero `Classical.choice`, Kernel `decide`) -/

inductive BBTree where
  | L : BBTree
  | B : Nat → BBTree → BBTree → BBTree

def isConflict (u v w : Nat) : Bool :=
  (u != w && v != w && u != v) &&
  (u + w == 2 * v || v + w == 2 * u || u + v == 2 * w)

theorem not_mem_of_conflict {S : Nat → Bool} (hS : Free3 S) {u v w : Nat}
    (hu : S u = true) (hv : S v = true) (hc : isConflict u v w = true) : S w = false := by
  unfold isConflict at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
  obtain ⟨⟨⟨huw, hvw⟩, huv⟩, hcase⟩ := hc
  cases hSw : S w
  · rfl
  · exfalso
    rcases hcase with (h1 | h2) | h3
    · by_cases hlt : u < w
      · have hd : 0 < v - u := by omega
        apply hS u (v - u) hd hu
        · rwa [show u + (v - u) = v by omega]
        · rwa [show u + 2 * (v - u) = w by omega]
      · have hd : 0 < v - w := by omega
        apply hS w (v - w) hd hSw
        · rwa [show w + (v - w) = v by omega]
        · rwa [show w + 2 * (v - w) = u by omega]
    · by_cases hlt : v < w
      · have hd : 0 < u - v := by omega
        apply hS v (u - v) hd hv
        · rwa [show v + (u - v) = u by omega]
        · rwa [show v + 2 * (u - v) = w by omega]
      · have hd : 0 < u - w := by omega
        apply hS w (u - w) hd hSw
        · rwa [show w + (u - w) = u by omega]
        · rwa [show w + 2 * (u - w) = v by omega]
    · by_cases hlt : u < v
      · have hd : 0 < w - u := by omega
        apply hS u (w - u) hd hu
        · rwa [show u + (w - u) = w by omega]
        · rwa [show u + 2 * (w - u) = v by omega]
      · have hd : 0 < w - v := by omega
        apply hS v (w - v) hd hv
        · rwa [show v + (w - v) = w by omega]
        · rwa [show v + 2 * (w - v) = u by omega]

def checkTree (lim : Nat) : BBTree → List Nat → List Nat → Bool
  | .L, chosen, avail => decide (chosen.length + avail.length ≤ lim)
  | .B v tInc tExc, chosen, avail =>
    let availInc := avail.filter (fun w => w != v && !(chosen.any (fun u => isConflict u v w)))
    let availExc := avail.filter (fun w => w != v)
    checkTree lim tInc (chosen ++ [v]) availInc && checkTree lim tExc chosen availExc

def countList (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if S x then 1 else 0) + countList S xs

theorem countList_le_length (S : Nat → Bool) (xs : List Nat) : countList S xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold countList List.length
    cases S x <;> simp <;> omega

theorem countList_le_filter_add (S : Nat → Bool) (xs : List Nat) (p : Nat → Bool)
    (hdrop : ∀ x, x ∈ xs → S x = true → p x = false → False) :
    countList S xs ≤ countList S (xs.filter p) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun y hy hSy hpy => hdrop y (List.mem_cons_of_mem x hy) hSy hpy)
    simp only [countList, List.filter]
    cases hp : p x
    · simp only
      cases hSx : S x
      · simp; omega
      · exfalso; exact hdrop x (List.mem_cons_self ..) hSx hp
    · simp only [countList]
      omega

theorem countList_le_erase_add_one (S : Nat → Bool) (xs : List Nat) (v : Nat)
    (hnd : xs.Nodup) (p : Nat → Bool)
    (hdrop : ∀ x, x ∈ xs → x ≠ v → S x = true → p x = false → False) :
    countList S xs ≤ 1 + countList S (xs.filter p) := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    have hnd_tail : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_mem : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [countList, List.filter]
    by_cases hxv : x = v
    · subst hxv
      have hrest : countList S xs ≤ countList S (xs.filter p) :=
        countList_le_filter_add S xs p (fun y hy hSy hpy =>
          hdrop y (List.mem_cons_of_mem x hy) (fun he => hx_not_mem (he ▸ hy)) hSy hpy)
      cases hp : p x
      · simp only
        cases S x <;> simp <;> omega
      · simp only [countList]
        cases S x <;> simp <;> omega
    · have ih' := ih hnd_tail (fun y hy hyv hSy hpy =>
        hdrop y (List.mem_cons_of_mem x hy) hyv hSy hpy)
      cases hp : p x
      · simp only
        cases hSx : S x
        · simp; omega
        · exfalso; exact hdrop x (List.mem_cons_self ..) hxv hSx hp
      · simp only [countList]
        omega

theorem checkTree_sound {S : Nat → Bool} (hS : Free3 S) {lim : Nat} (t : BBTree)
    (chosen avail : List Nat) (hnd : avail.Nodup)
    (hchosen : ∀ u, u ∈ chosen → S u = true)
    (hchk : checkTree lim t chosen avail = true) :
    chosen.length + countList S avail ≤ lim := by
  induction t generalizing chosen avail with
  | L =>
    unfold checkTree at hchk
    have hle := of_decide_eq_true hchk
    have hcl := countList_le_length S avail
    omega
  | B v tInc tExc ihInc ihExc =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hSv : S v = true
    · let p : Nat → Bool := fun w => w != v && !(chosen.any (fun u => isConflict u v w))
      have hnd' : (avail.filter p).Nodup := hnd.filter p
      have hch' : ∀ u, u ∈ chosen ++ [v] → S u = true := by
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with h1 | rfl
        · exact hchosen u h1
        · exact hSv
      have hrec := ihInc (chosen ++ [v]) (avail.filter p) hnd' hch' hchk.1
      rw [List.length_append, List.length_singleton] at hrec
      have hstep : countList S avail ≤ 1 + countList S (avail.filter p) := by
        apply countList_le_erase_add_one S avail v hnd p
        intro w _ hwv hSw hpw
        unfold p at hpw
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
          List.any_eq_true] at hpw
        rcases hpw with rfl | ⟨u, hu, hconf⟩
        · exact hwv rfl
        · have hf := not_mem_of_conflict hS (hchosen u hu) hSv hconf
          rw [hSw] at hf
          cases hf
      omega
    · have hSv_f : S v = false := by cases h : S v <;> simp_all
      let p : Nat → Bool := fun w => w != v
      have hnd' : (avail.filter p).Nodup := hnd.filter p
      have hrec := ihExc chosen (avail.filter p) hnd' hchosen hchk.2
      have hstep : countList S avail ≤ countList S (avail.filter p) := by
        apply countList_le_filter_add S avail p
        intro w _ hSw hpw
        unfold p at hpw
        simp only [bne_eq_false_iff_eq] at hpw
        subst hpw
        rw [hSv_f] at hSw
        cases hSw
      omega

theorem countBool_eq_countList_range (S : Nat → Bool) (n : Nat) :
    countBool S n = countList S (List.range n) := by
  have hgen : ∀ xs ys, countList S (xs ++ ys) = countList S xs + countList S ys := by
    intro xs ys
    induction xs with
    | nil => simp [countList]
    | cons x xs ih => simp only [List.cons_append, countList, ih, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, hgen, ← ih]
    simp only [countBool, countList, Nat.add_zero]

theorem bound_of_tree {n lim : Nat} (t : BBTree)
    (hchk : checkTree lim t [] (List.range n) = true)
    {S : Nat → Bool} (hS : Free3 S) : countBool S n ≤ lim := by
  rw [countBool_eq_countList_range]
  have h := checkTree_sound hS t [] (List.range n) (List.nodup_range) (by intro u hu; cases hu) hchk
  simpa using h


private def tree_3_2 : BBTree := (.B 1 (.B 0 .L .L) .L)
set_option maxHeartbeats 4000000 in
private theorem check_3_2 : checkTree 2 tree_3_2 [] (List.range 3) = true := by decide
theorem free3_count_3_le_2 {S : Nat → Bool} (hS : Free3 S) : countBool S 3 ≤ 2 :=
  bound_of_tree tree_3_2 check_3_2 hS

private def tree_4_3 : BBTree := (.B 1 (.B 2 .L .L) .L)
set_option maxHeartbeats 4000000 in
private theorem check_4_3 : checkTree 3 tree_4_3 [] (List.range 4) = true := by decide
theorem free3_count_4_le_3 {S : Nat → Bool} (hS : Free3 S) : countBool S 4 ≤ 3 :=
  bound_of_tree tree_4_3 check_4_3 hS

private def tree_8_4 : BBTree := (.B 3 (.B 5 (.B 6 .L .L) (.B 2 (.B 6 .L .L) (.B 6 (.B 4 (.B 1 .L .L) .L) (.B 4 (.B 1 .L .L) .L)))) (.B 4 (.B 2 (.B 1 .L .L) (.B 5 (.B 1 .L .L) (.B 1 .L .L))) (.B 2 (.B 1 (.B 5 (.B 6 .L .L) .L) (.B 5 (.B 6 .L .L) .L)) (.B 5 (.B 6 .L .L) .L))))
set_option maxHeartbeats 4000000 in
private theorem check_8_4 : checkTree 4 tree_8_4 [] (List.range 8) = true := by decide
theorem free3_count_8_le_4 {S : Nat → Bool} (hS : Free3 S) : countBool S 8 ≤ 4 :=
  bound_of_tree tree_8_4 check_8_4 hS

private def tree_10_5 : BBTree := (.B 4 (.B 6 (.B 3 .L (.B 7 .L .L)) (.B 3 (.B 7 (.B 8 .L .L) (.B 8 .L .L)) (.B 0 (.B 7 .L .L) (.B 7 (.B 9 .L .L) (.B 5 (.B 2 .L .L) .L))))) (.B 5 (.B 7 (.B 2 .L .L) (.B 1 (.B 2 .L .L) (.B 2 (.B 3 (.B 6 .L .L) .L) (.B 3 (.B 6 .L .L) .L)))) (.B 3 (.B 6 (.B 2 .L .L) (.B 2 (.B 7 (.B 8 .L .L) .L) (.B 7 (.B 8 .L .L) .L))) (.B 6 (.B 7 (.B 2 (.B 1 .L .L) .L) (.B 2 (.B 1 .L .L) .L)) (.B 2 (.B 1 .L .L) .L)))))
set_option maxHeartbeats 4000000 in
private theorem check_10_5 : checkTree 5 tree_10_5 [] (List.range 10) = true := by decide
theorem free3_count_10_le_5 {S : Nat → Bool} (hS : Free3 S) : countBool S 10 ≤ 5 :=
  bound_of_tree tree_10_5 check_10_5 hS

private def tree_12_6 : BBTree := (.B 5 (.B 7 (.B 4 (.B 8 .L .L) (.B 8 .L (.B 10 .L .L))) (.B 4 (.B 8 .L (.B 0 .L (.B 9 .L .L))) (.B 8 (.B 10 .L (.B 1 .L .L)) (.B 1 (.B 0 .L .L) (.B 10 (.B 6 .L .L) (.B 6 (.B 3 .L .L) .L)))))) (.B 6 (.B 8 (.B 3 .L (.B 1 .L .L)) (.B 3 (.B 2 .L (.B 11 .L .L)) (.B 2 (.B 1 .L .L) (.B 1 (.B 4 .L .L) (.B 4 (.B 7 .L .L) .L))))) (.B 4 (.B 7 (.B 3 .L (.B 8 .L .L)) (.B 2 (.B 8 (.B 9 .L .L) .L) (.B 8 (.B 9 .L .L) (.B 3 (.B 9 (.B 10 .L .L) .L) .L)))) (.B 7 (.B 9 (.B 3 (.B 2 .L .L) .L) (.B 3 (.B 2 .L .L) (.B 8 (.B 2 (.B 1 .L .L) .L) .L))) (.B 3 (.B 2 (.B 8 (.B 9 .L .L) .L) (.B 8 (.B 9 .L .L) .L)) (.B 8 (.B 9 .L .L) .L))))))
set_option maxHeartbeats 4000000 in
private theorem check_12_6 : checkTree 6 tree_12_6 [] (List.range 12) = true := by decide
theorem free3_count_12_le_6 {S : Nat → Bool} (hS : Free3 S) : countBool S 12 ≤ 6 :=
  bound_of_tree tree_12_6 check_12_6 hS

private def tree_13_7 : BBTree := (.B 6 (.B 4 (.B 7 (.B 3 .L .L) (.B 3 .L (.B 12 .L .L))) (.B 7 (.B 3 .L (.B 12 .L (.B 11 .L .L))) (.B 3 (.B 1 .L (.B 10 .L .L)) (.B 10 (.B 11 .L .L) (.B 12 .L (.B 1 .L .L)))))) (.B 5 (.B 3 (.B 8 .L (.B 10 .L .L)) (.B 8 (.B 9 .L (.B 4 .L .L)) (.B 9 (.B 10 .L .L) (.B 10 (.B 7 .L .L) (.B 7 (.B 4 .L .L) .L))))) (.B 7 (.B 4 (.B 8 .L (.B 2 .L .L)) (.B 9 (.B 2 .L .L) (.B 3 (.B 2 .L .L) (.B 2 .L .L)))) (.B 4 (.B 8 (.B 3 .L .L) (.B 2 .L (.B 3 (.B 9 (.B 10 .L .L) .L) .L))) (.B 8 (.B 10 .L (.B 3 (.B 2 .L .L) .L)) (.B 3 (.B 2 .L .L) .L))))))
set_option maxHeartbeats 4000000 in
private theorem check_13_7 : checkTree 7 tree_13_7 [] (List.range 13) = true := by decide
theorem free3_count_13_le_7 {S : Nat → Bool} (hS : Free3 S) : countBool S 13 ≤ 7 :=
  bound_of_tree tree_13_7 check_13_7 hS

private def tree_19_8 : BBTree := (.B 9 (.B 7 (.B 12 (.B 14 .L (.B 10 (.B 0 .L .L) (.B 1 .L (.B 0 .L .L)))) (.B 13 (.B 14 (.B 16 .L .L) (.B 3 (.B 2 .L .L) (.B 2 (.B 4 .L .L) (.B 0 .L .L)))) (.B 4 (.B 2 .L (.B 3 .L (.B 0 .L .L))) (.B 3 (.B 2 (.B 10 .L .L) (.B 17 .L (.B 0 .L .L))) (.B 0 (.B 2 .L (.B 1 .L .L)) (.B 2 (.B 10 .L (.B 1 .L .L)) (.B 1 (.B 10 (.B 14 .L .L) .L) (.B 10 (.B 14 .L .L) .L)))))))) (.B 13 (.B 8 (.B 12 .L (.B 4 .L (.B 14 .L (.B 16 .L .L)))) (.B 12 (.B 16 (.B 0 .L .L) (.B 0 (.B 2 .L .L) (.B 10 (.B 2 .L .L) .L))) (.B 14 (.B 10 .L (.B 16 .L (.B 6 .L .L))) (.B 3 (.B 2 .L (.B 10 .L .L)) (.B 16 (.B 0 .L .L) (.B 0 (.B 2 .L .L) (.B 10 (.B 2 .L .L) .L))))))) (.B 10 (.B 6 (.B 5 .L (.B 4 (.B 1 .L .L) (.B 1 .L .L))) (.B 5 (.B 4 .L (.B 14 .L (.B 2 .L .L))) (.B 14 (.B 3 .L (.B 16 .L .L)) (.B 3 (.B 2 .L (.B 4 .L .L)) (.B 2 (.B 1 .L .L) (.B 12 (.B 4 .L .L) (.B 4 .L .L))))))) (.B 6 (.B 4 (.B 11 .L (.B 1 .L .L)) (.B 1 (.B 2 .L (.B 8 .L .L)) (.B 16 (.B 18 .L (.B 15 .L .L)) (.B 0 (.B 8 (.B 11 .L (.B 2 .L .L)) (.B 11 (.B 17 .L .L) .L)) (.B 8 (.B 11 .L (.B 2 .L .L)) (.B 11 (.B 17 .L .L) .L)))))) (.B 15 (.B 16 (.B 8 .L (.B 5 .L .L)) (.B 1 (.B 0 .L .L) (.B 4 (.B 0 .L (.B 11 .L .L)) (.B 0 (.B 8 (.B 11 .L .L) .L) (.B 8 (.B 11 .L .L) .L))))) (.B 1 (.B 2 (.B 14 .L .L) (.B 4 (.B 8 .L (.B 18 .L .L)) (.B 0 (.B 8 .L .L) (.B 8 (.B 11 .L .L) .L)))) (.B 4 (.B 2 (.B 8 .L .L) (.B 8 (.B 11 .L .L) (.B 18 .L (.B 5 .L .L)))) (.B 2 (.B 8 (.B 0 .L .L) (.B 0 (.B 11 (.B 17 .L .L) .L) (.B 11 (.B 17 .L .L) .L))) (.B 0 (.B 8 (.B 11 .L .L) (.B 11 (.B 17 .L .L) .L)) (.B 8 (.B 11 .L (.B 12 .L .L)) (.B 11 (.B 17 .L .L) .L))))))))))) (.B 8 (.B 6 (.B 11 (.B 13 .L (.B 12 .L (.B 3 .L .L))) (.B 12 (.B 13 (.B 15 .L .L) (.B 2 .L (.B 15 .L .L))) (.B 13 (.B 15 .L (.B 2 .L (.B 16 .L .L))) (.B 2 (.B 1 .L (.B 0 .L .L)) (.B 0 (.B 15 .L .L) (.B 15 (.B 16 .L .L) (.B 5 (.B 3 .L .L) .L))))))) (.B 12 (.B 13 (.B 7 .L (.B 15 .L .L)) (.B 2 (.B 1 .L (.B 15 .L .L)) (.B 11 (.B 7 .L (.B 15 .L .L)) (.B 15 (.B 7 .L .L) (.B 7 (.B 5 .L .L) (.B 5 (.B 3 .L .L) .L)))))) (.B 11 (.B 13 (.B 10 (.B 4 .L .L) (.B 0 .L (.B 7 .L .L))) (.B 7 (.B 4 .L (.B 16 (.B 17 .L .L) (.B 10 (.B 2 .L .L) .L))) (.B 4 (.B 10 (.B 3 .L .L) (.B 3 .L .L)) (.B 15 (.B 16 .L (.B 10 (.B 3 .L .L) .L)) (.B 16 (.B 17 .L .L) (.B 10 (.B 3 .L .L) .L)))))) (.B 13 (.B 15 (.B 10 .L (.B 0 .L .L)) (.B 10 (.B 5 .L (.B 4 .L .L)) (.B 2 (.B 0 .L .L) (.B 0 .L (.B 7 .L .L))))) (.B 2 (.B 1 (.B 10 .L .L) (.B 4 (.B 10 .L .L) (.B 10 (.B 3 .L .L) (.B 16 .L .L)))) (.B 0 (.B 10 (.B 14 .L (.B 3 .L .L)) (.B 7 (.B 5 .L .L) (.B 15 .L .L))) (.B 15 (.B 16 (.B 10 .L .L) (.B 10 (.B 7 .L .L) (.B 7 (.B 5 .L .L) .L))) (.B 10 (.B 4 (.B 3 .L .L) (.B 14 (.B 3 .L .L) (.B 3 .L .L))) (.B 7 (.B 5 (.B 4 .L .L) (.B 4 .L .L)) (.B 5 (.B 3 .L .L) .L)))))))))) (.B 10 (.B 14 (.B 7 (.B 11 .L (.B 5 .L (.B 3 .L .L))) (.B 15 (.B 17 .L (.B 11 (.B 4 (.B 2 .L .L) .L) .L)) (.B 16 (.B 17 .L (.B 5 .L .L)) (.B 17 (.B 5 .L .L) (.B 5 (.B 3 .L .L) (.B 11 (.B 13 (.B 4 (.B 2 .L .L) .L) .L) .L)))))) (.B 7 (.B 5 (.B 12 .L (.B 11 .L .L)) (.B 11 (.B 6 .L (.B 2 .L .L)) (.B 2 (.B 3 .L .L) (.B 17 (.B 16 .L .L) (.B 6 (.B 12 .L (.B 3 .L .L)) (.B 12 (.B 15 .L .L) .L)))))) (.B 5 (.B 4 (.B 11 .L (.B 2 .L .L)) (.B 11 (.B 6 .L (.B 13 .L .L)) (.B 3 (.B 2 .L .L) (.B 2 .L (.B 13 .L .L))))) (.B 2 (.B 4 (.B 11 .L .L) (.B 3 (.B 11 .L .L) (.B 11 (.B 13 .L .L) (.B 13 .L .L)))) (.B 16 (.B 17 .L (.B 11 .L (.B 6 (.B 12 .L .L) .L))) (.B 11 (.B 6 (.B 3 .L (.B 13 .L .L)) (.B 13 (.B 4 .L .L) (.B 4 .L .L))) (.B 3 (.B 6 (.B 12 .L .L) (.B 12 (.B 15 .L .L) .L)) (.B 6 (.B 12 .L (.B 13 (.B 15 .L .L) .L)) (.B 12 (.B 15 .L .L) .L))))))))) (.B 7 (.B 11 (.B 6 (.B 12 .L (.B 4 .L (.B 14 .L .L))) (.B 12 (.B 4 .L (.B 14 .L .L)) (.B 4 (.B 14 .L (.B 5 .L .L)) (.B 14 (.B 13 .L .L) (.B 5 (.B 13 .L .L) (.B 13 .L .L)))))) (.B 12 (.B 6 (.B 13 .L (.B 4 .L .L)) (.B 14 (.B 5 .L .L) (.B 1 (.B 5 .L .L) (.B 5 (.B 15 .L .L) (.B 15 .L .L))))) (.B 5 (.B 1 (.B 0 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 15 .L (.B 16 .L .L)) (.B 13 (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)))) (.B 1 (.B 2 (.B 6 (.B 14 (.B 16 .L .L) .L) .L) (.B 14 (.B 16 .L .L) (.B 6 (.B 3 .L .L) .L))) (.B 14 (.B 15 (.B 6 (.B 4 .L .L) .L) (.B 16 (.B 6 (.B 4 .L .L) .L) (.B 6 (.B 4 .L .L) .L))) (.B 6 (.B 4 (.B 3 (.B 13 (.B 15 .L .L) .L) (.B 13 (.B 15 .L .L) .L)) (.B 3 (.B 13 (.B 15 .L .L) .L) (.B 13 (.B 15 .L .L) .L))) (.B 13 (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)))))))) (.B 11 (.B 6 (.B 12 (.B 5 .L (.B 4 .L .L)) (.B 4 (.B 13 .L .L) (.B 17 (.B 13 .L .L) (.B 13 (.B 3 .L .L) (.B 3 .L .L))))) (.B 13 (.B 17 (.B 18 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 3 .L (.B 2 .L .L)) (.B 5 (.B 3 (.B 14 (.B 16 .L .L) .L) (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)))) (.B 17 (.B 16 (.B 12 (.B 4 (.B 2 .L .L) .L) .L) (.B 4 (.B 2 .L .L) (.B 12 (.B 15 .L .L) .L))) (.B 4 (.B 3 (.B 12 (.B 14 .L .L) .L) (.B 2 (.B 12 (.B 14 .L .L) .L) (.B 12 (.B 14 .L .L) .L))) (.B 12 (.B 14 (.B 15 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L)) (.B 15 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L))) (.B 5 (.B 3 (.B 14 (.B 16 .L .L) .L) (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L))))))) (.B 6 (.B 12 (.B 4 (.B 14 .L (.B 13 (.B 15 .L .L) .L)) (.B 14 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 (.B 13 (.B 15 .L .L) .L) (.B 13 (.B 15 .L .L) .L)) (.B 13 (.B 15 .L .L) .L)))) (.B 4 (.B 3 (.B 13 (.B 15 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)) (.B 13 (.B 15 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L))) (.B 3 (.B 1 (.B 13 (.B 15 .L .L) .L) (.B 5 (.B 13 (.B 15 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)) (.B 13 (.B 15 .L .L) .L))) (.B 5 (.B 13 (.B 15 (.B 2 (.B 1 .L .L) .L) (.B 14 (.B 16 (.B 2 (.B 1 .L .L) .L) (.B 2 (.B 1 .L .L) .L)) (.B 2 (.B 1 .L .L) .L))) (.B 14 (.B 16 .L (.B 15 (.B 2 (.B 1 .L .L) .L) .L)) (.B 15 (.B 16 .L .L) .L))) (.B 13 (.B 15 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)))))) (.B 12 (.B 14 (.B 15 (.B 5 (.B 3 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)) (.B 5 (.B 3 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))) (.B 15 (.B 17 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L (.B 13 (.B 4 (.B 2 .L .L) .L) .L)) (.B 13 (.B 4 (.B 2 .L .L) .L) .L))) (.B 5 (.B 3 (.B 13 (.B 2 (.B 16 (.B 17 .L .L) .L) .L) .L) (.B 13 (.B 4 (.B 2 (.B 16 (.B 17 .L .L) .L) (.B 16 (.B 17 .L .L) .L)) (.B 2 (.B 1 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))) (.B 13 (.B 4 (.B 2 .L (.B 3 (.B 16 (.B 17 .L .L) .L) .L)) (.B 3 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))))) (.B 5 (.B 3 (.B 13 (.B 15 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)) (.B 13 (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 (.B 14 (.B 16 .L .L) .L) (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L))) (.B 4 (.B 2 (.B 14 (.B 16 .L .L) .L) (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)))) (.B 13 (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L))) (.B 4 (.B 2 .L (.B 14 (.B 16 .L .L) .L)) (.B 14 (.B 16 .L .L) .L)))))))))))
set_option maxHeartbeats 4000000 in
private theorem check_19_8 : checkTree 8 tree_19_8 [] (List.range 19) = true := by decide
theorem free3_count_19_le_8 {S : Nat → Bool} (hS : Free3 S) : countBool S 19 ≤ 8 :=
  bound_of_tree tree_19_8 check_19_8 hS

private def tree_21_9 : BBTree := (.B 10 (.B 8 (.B 13 (.B 15 .L (.B 14 (.B 0 .L .L) (.B 5 .L (.B 0 .L (.B 1 .L .L))))) (.B 14 (.B 0 .L (.B 15 .L (.B 4 .L (.B 3 .L .L)))) (.B 5 (.B 3 .L (.B 4 .L (.B 1 .L .L))) (.B 4 (.B 15 (.B 11 .L .L) (.B 3 .L (.B 18 .L .L))) (.B 15 (.B 17 .L (.B 11 .L (.B 16 .L .L))) (.B 0 (.B 2 .L (.B 3 .L .L)) (.B 3 (.B 11 .L (.B 2 .L .L)) (.B 2 (.B 11 .L .L) (.B 1 .L .L))))))))) (.B 14 (.B 15 (.B 9 .L (.B 11 .L (.B 7 .L (.B 17 .L .L)))) (.B 9 (.B 13 .L (.B 5 .L (.B 17 .L (.B 0 .L .L)))) (.B 7 (.B 3 .L (.B 17 .L (.B 1 .L .L))) (.B 17 (.B 16 .L (.B 5 .L .L)) (.B 16 (.B 0 .L (.B 1 .L .L)) (.B 0 (.B 2 .L .L) (.B 1 (.B 3 .L .L) (.B 11 (.B 3 .L .L) .L)))))))) (.B 11 (.B 15 (.B 6 .L (.B 4 .L (.B 17 .L .L))) (.B 7 (.B 6 .L (.B 5 (.B 2 .L .L) (.B 2 .L (.B 1 .L .L)))) (.B 6 (.B 5 .L (.B 3 .L (.B 20 .L .L))) (.B 5 (.B 4 .L (.B 3 .L (.B 2 .L .L))) (.B 4 (.B 3 .L (.B 2 .L .L)) (.B 3 (.B 2 .L .L) (.B 2 .L (.B 13 .L .L)))))))) (.B 7 (.B 5 (.B 12 .L (.B 2 .L .L)) (.B 2 (.B 1 .L (.B 20 .L (.B 9 .L .L))) (.B 17 (.B 15 .L (.B 18 .L (.B 1 .L .L))) (.B 20 (.B 16 .L (.B 19 .L .L)) (.B 1 (.B 9 (.B 12 .L (.B 3 .L .L)) (.B 12 (.B 6 .L .L) .L)) (.B 9 (.B 12 .L (.B 3 .L .L)) (.B 12 (.B 6 .L .L) .L))))))) (.B 5 (.B 4 (.B 9 (.B 12 .L .L) (.B 12 .L (.B 2 .L .L))) (.B 1 (.B 2 .L (.B 13 .L .L)) (.B 13 (.B 6 .L (.B 12 .L .L)) (.B 2 (.B 9 .L .L) (.B 12 (.B 6 .L .L) (.B 3 .L .L)))))) (.B 16 (.B 20 (.B 2 .L .L) (.B 17 (.B 9 .L .L) (.B 2 .L (.B 1 (.B 9 (.B 12 .L .L) .L) (.B 9 (.B 12 .L .L) .L))))) (.B 2 (.B 3 (.B 15 .L .L) (.B 0 .L (.B 15 (.B 17 .L .L) (.B 1 .L .L)))) (.B 20 (.B 19 (.B 12 .L .L) (.B 12 (.B 6 .L .L) (.B 13 .L .L))) (.B 3 (.B 9 (.B 18 .L .L) (.B 6 (.B 12 .L .L) (.B 1 .L .L))) (.B 1 (.B 9 (.B 12 .L .L) (.B 12 (.B 6 .L .L) .L)) (.B 9 (.B 12 .L (.B 13 .L .L)) (.B 12 (.B 6 .L .L) .L)))))))))))) (.B 9 (.B 7 (.B 12 (.B 14 .L (.B 13 (.B 20 .L .L) (.B 4 .L (.B 16 .L .L)))) (.B 13 (.B 14 (.B 6 .L .L) (.B 6 (.B 2 .L .L) (.B 15 (.B 16 .L .L) (.B 16 .L .L)))) (.B 14 (.B 16 .L (.B 3 .L (.B 17 .L .L))) (.B 3 (.B 2 .L (.B 1 .L (.B 18 .L .L))) (.B 1 (.B 2 .L (.B 18 .L .L)) (.B 16 (.B 18 .L (.B 15 .L .L)) (.B 18 (.B 19 .L .L) (.B 6 (.B 4 .L .L) .L)))))))) (.B 13 (.B 14 (.B 8 .L (.B 6 .L (.B 16 .L .L))) (.B 6 (.B 8 (.B 16 .L .L) (.B 16 .L (.B 4 .L .L))) (.B 8 (.B 16 .L (.B 12 .L (.B 15 .L .L))) (.B 15 (.B 16 .L (.B 18 .L .L)) (.B 16 (.B 18 .L .L) (.B 18 (.B 19 .L .L) (.B 12 (.B 4 .L .L) .L))))))) (.B 12 (.B 16 (.B 5 (.B 17 .L .L) (.B 17 .L (.B 18 .L .L))) (.B 4 (.B 5 .L (.B 2 .L (.B 18 .L .L))) (.B 5 (.B 11 (.B 2 .L .L) (.B 8 (.B 14 .L .L) (.B 18 .L .L))) (.B 14 (.B 8 .L (.B 17 .L (.B 18 .L .L))) (.B 17 (.B 18 .L (.B 11 (.B 3 .L .L) .L)) (.B 18 (.B 19 .L .L) (.B 11 (.B 3 .L .L) .L))))))) (.B 14 (.B 8 (.B 15 .L (.B 16 .L (.B 1 .L .L))) (.B 16 (.B 17 .L (.B 6 .L .L)) (.B 17 (.B 3 .L .L) (.B 3 (.B 1 .L .L) (.B 5 (.B 18 .L .L) (.B 18 .L .L)))))) (.B 3 (.B 2 (.B 11 .L (.B 8 .L .L)) (.B 5 (.B 11 .L (.B 18 .L .L)) (.B 11 (.B 18 .L (.B 17 .L .L)) (.B 17 (.B 18 .L .L) (.B 18 .L .L))))) (.B 1 (.B 2 (.B 11 .L (.B 8 .L .L)) (.B 11 (.B 15 .L (.B 18 .L .L)) (.B 8 (.B 0 .L .L) (.B 18 .L .L)))) (.B 16 (.B 18 (.B 11 .L .L) (.B 11 (.B 8 .L (.B 15 .L .L)) (.B 8 (.B 6 .L .L) (.B 15 .L .L)))) (.B 18 (.B 19 (.B 11 .L .L) (.B 11 (.B 5 .L .L) (.B 8 (.B 6 .L .L) .L))) (.B 11 (.B 5 (.B 6 .L .L) (.B 15 (.B 2 .L .L) (.B 2 .L .L))) (.B 8 (.B 4 .L (.B 5 .L .L)) (.B 6 (.B 4 .L .L) .L))))))))))) (.B 11 (.B 15 (.B 8 (.B 4 .L (.B 16 .L (.B 12 (.B 6 .L .L) (.B 2 .L .L)))) (.B 16 (.B 18 .L (.B 20 .L (.B 12 (.B 5 (.B 3 .L .L) .L) .L))) (.B 17 (.B 18 (.B 6 .L .L) (.B 6 (.B 2 .L .L) (.B 2 .L .L))) (.B 18 (.B 6 (.B 3 .L .L) (.B 2 .L .L)) (.B 6 (.B 4 .L (.B 0 .L .L)) (.B 2 (.B 4 .L .L) (.B 12 (.B 4 .L .L) .L))))))) (.B 8 (.B 6 (.B 13 .L (.B 12 .L (.B 3 .L .L))) (.B 12 (.B 7 .L (.B 3 (.B 2 .L .L) (.B 2 .L .L))) (.B 3 (.B 4 .L (.B 2 .L .L)) (.B 4 (.B 7 (.B 13 .L .L) (.B 2 .L .L)) (.B 13 (.B 7 .L (.B 16 .L .L)) (.B 16 (.B 18 .L .L) (.B 2 .L .L))))))) (.B 6 (.B 12 (.B 7 .L (.B 5 .L (.B 4 .L .L))) (.B 5 (.B 3 .L (.B 20 .L .L)) (.B 3 (.B 4 .L .L) (.B 4 (.B 13 .L .L) (.B 20 .L (.B 14 .L .L)))))) (.B 3 (.B 5 (.B 12 (.B 16 .L .L) (.B 2 .L .L)) (.B 2 (.B 12 .L .L) (.B 12 (.B 14 .L (.B 4 .L .L)) (.B 14 (.B 18 .L .L) (.B 4 .L .L))))) (.B 17 (.B 18 (.B 12 .L .L) (.B 12 (.B 20 .L .L) (.B 2 (.B 0 .L .L) (.B 7 (.B 13 .L .L) .L)))) (.B 12 (.B 20 (.B 19 .L .L) (.B 7 (.B 14 .L (.B 4 .L .L)) (.B 14 (.B 5 .L .L) (.B 5 .L .L)))) (.B 4 (.B 2 (.B 7 .L .L) (.B 7 (.B 13 .L .L) (.B 13 (.B 16 .L .L) .L))) (.B 2 (.B 1 (.B 7 .L .L) (.B 7 (.B 13 .L .L) .L)) (.B 7 (.B 13 .L (.B 14 .L .L)) (.B 13 (.B 16 .L .L) .L)))))))))) (.B 8 (.B 4 (.B 3 (.B 1 (.B 14 .L .L) (.B 14 (.B 16 .L .L) (.B 7 (.B 15 (.B 17 .L .L) .L) .L))) (.B 14 (.B 15 .L (.B 18 .L (.B 7 .L .L))) (.B 1 (.B 13 (.B 5 .L .L) (.B 5 .L .L)) (.B 13 (.B 19 .L (.B 5 .L .L)) (.B 5 (.B 7 (.B 15 (.B 17 .L .L) .L) .L) (.B 7 (.B 15 (.B 17 .L .L) .L) .L)))))) (.B 13 (.B 14 (.B 7 .L (.B 16 .L .L)) (.B 7 (.B 12 .L (.B 5 .L .L)) (.B 16 (.B 15 .L .L) (.B 15 (.B 6 .L .L) (.B 6 (.B 12 .L .L) (.B 5 .L .L)))))) (.B 14 (.B 16 (.B 7 .L .L) (.B 7 (.B 12 (.B 5 .L .L) (.B 5 .L .L)) (.B 15 (.B 12 (.B 19 .L .L) (.B 17 .L .L)) (.B 12 (.B 6 .L (.B 5 .L .L)) (.B 6 (.B 3 .L .L) .L))))) (.B 16 (.B 15 (.B 7 (.B 5 .L .L) (.B 5 .L .L)) (.B 18 (.B 7 .L .L) (.B 7 (.B 5 .L .L) (.B 5 .L .L)))) (.B 7 (.B 12 (.B 5 .L (.B 15 .L .L)) (.B 5 (.B 15 .L .L) (.B 15 (.B 17 .L .L) (.B 3 (.B 2 .L .L) .L)))) (.B 5 (.B 1 (.B 12 .L .L) (.B 12 (.B 6 .L .L) (.B 6 (.B 3 .L .L) .L))) (.B 15 (.B 12 (.B 6 .L .L) (.B 17 .L .L)) (.B 12 (.B 6 .L (.B 3 (.B 2 .L .L) .L)) (.B 6 (.B 3 .L .L) .L))))))))) (.B 12 (.B 7 (.B 13 (.B 6 .L (.B 20 .L (.B 5 .L .L))) (.B 6 (.B 4 .L (.B 16 .L .L)) (.B 14 (.B 5 .L (.B 4 .L .L)) (.B 5 (.B 4 .L .L) (.B 4 .L (.B 15 .L .L)))))) (.B 6 (.B 4 (.B 14 .L (.B 13 (.B 15 .L .L) .L)) (.B 13 (.B 19 .L (.B 15 .L .L)) (.B 16 (.B 5 .L .L) (.B 5 (.B 3 .L .L) (.B 14 (.B 17 .L .L) .L))))) (.B 14 (.B 20 (.B 18 .L (.B 5 .L .L)) (.B 5 (.B 3 .L (.B 15 .L .L)) (.B 15 (.B 17 .L .L) (.B 4 (.B 2 .L .L) .L)))) (.B 20 (.B 18 (.B 13 (.B 5 (.B 3 .L .L) .L) .L) (.B 5 (.B 3 .L .L) (.B 13 (.B 15 .L .L) .L))) (.B 5 (.B 3 (.B 15 .L .L) (.B 15 (.B 17 .L .L) (.B 13 (.B 4 (.B 2 .L .L) .L) .L))) (.B 15 (.B 17 .L (.B 13 (.B 16 .L .L) .L)) (.B 13 (.B 16 (.B 17 .L .L) (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)))))))) (.B 7 (.B 13 (.B 6 (.B 14 (.B 4 .L .L) (.B 15 (.B 4 .L .L) (.B 4 .L .L))) (.B 14 (.B 5 (.B 16 .L .L) (.B 16 .L .L)) (.B 5 (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 .L .L) .L)) (.B 15 (.B 4 (.B 2 .L .L) .L) (.B 4 (.B 2 .L .L) .L))))) (.B 5 (.B 14 (.B 16 (.B 4 .L .L) (.B 4 (.B 17 .L .L) (.B 17 .L .L))) (.B 4 (.B 2 (.B 15 (.B 17 .L .L) .L) (.B 15 (.B 17 .L .L) .L)) (.B 15 (.B 17 .L (.B 16 (.B 18 .L .L) .L)) (.B 16 (.B 18 .L .L) .L)))) (.B 14 (.B 16 (.B 4 (.B 2 .L .L) (.B 17 .L .L)) (.B 4 (.B 2 .L (.B 17 .L .L)) (.B 17 (.B 19 .L .L) (.B 6 (.B 15 (.B 3 (.B 2 .L .L) .L) .L) .L)))) (.B 4 (.B 2 .L (.B 6 (.B 3 (.B 15 (.B 17 .L .L) .L) (.B 15 (.B 17 .L .L) .L)) (.B 15 (.B 17 .L .L) .L))) (.B 6 (.B 3 (.B 2 (.B 15 (.B 17 .L .L) .L) (.B 15 (.B 17 .L .L) .L)) (.B 15 (.B 17 .L (.B 16 (.B 18 .L .L) .L)) (.B 16 (.B 18 .L .L) .L))) (.B 15 (.B 17 .L (.B 16 (.B 18 .L .L) .L)) (.B 16 (.B 18 .L .L) .L))))))) (.B 13 (.B 15 (.B 6 (.B 4 (.B 16 .L .L) (.B 16 (.B 3 .L .L) (.B 3 .L .L))) (.B 16 (.B 18 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L)) (.B 5 (.B 3 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)))) (.B 6 (.B 4 (.B 16 (.B 18 .L .L) (.B 3 .L .L)) (.B 16 (.B 18 .L (.B 3 .L .L)) (.B 3 (.B 1 .L .L) (.B 14 (.B 5 (.B 17 (.B 18 .L .L) .L) .L) .L)))) (.B 16 (.B 18 .L (.B 14 (.B 17 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L)) (.B 5 (.B 3 .L .L) .L))) (.B 14 (.B 17 (.B 18 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L)) (.B 5 (.B 3 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))) (.B 5 (.B 3 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L)))))) (.B 6 (.B 4 (.B 3 (.B 14 (.B 16 .L (.B 17 .L .L)) (.B 15 (.B 17 .L .L) .L)) (.B 14 (.B 16 .L (.B 17 .L .L)) (.B 15 (.B 17 .L .L) .L))) (.B 3 (.B 1 (.B 14 (.B 16 .L .L) .L) (.B 14 (.B 16 .L (.B 17 .L .L)) (.B 5 (.B 15 (.B 17 .L .L) .L) .L))) (.B 14 (.B 16 (.B 17 .L .L) (.B 17 (.B 19 .L .L) (.B 5 (.B 15 (.B 2 (.B 1 .L .L) .L) .L) .L))) (.B 5 (.B 15 (.B 17 .L (.B 16 (.B 18 .L .L) .L)) (.B 16 (.B 18 .L .L) .L)) (.B 15 (.B 17 .L .L) .L))))) (.B 14 (.B 16 (.B 17 (.B 5 (.B 3 .L .L) .L) (.B 5 (.B 3 .L .L) .L)) (.B 17 (.B 19 .L (.B 5 (.B 3 .L .L) .L)) (.B 5 (.B 3 .L (.B 15 (.B 4 (.B 2 .L .L) .L) .L)) (.B 15 (.B 4 (.B 2 .L .L) .L) .L)))) (.B 5 (.B 3 (.B 15 (.B 17 .L .L) .L) (.B 15 (.B 17 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))) (.B 15 (.B 17 .L (.B 4 (.B 2 .L .L) .L)) (.B 4 (.B 2 .L .L) .L))))))))))))
set_option maxHeartbeats 4000000 in
private theorem check_21_9 : checkTree 9 tree_21_9 [] (List.range 21) = true := by decide
theorem free3_count_21_le_9 {S : Nat → Bool} (hS : Free3 S) : countBool S 21 ≤ 9 :=
  bound_of_tree tree_21_9 check_21_9 hS

def ubBase21 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 5
  | 10 => 5
  | 11 => 6
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 8
  | 16 => 8
  | 17 => 8
  | 18 => 8
  | 19 => 8
  | 20 => 9
  | _ => 9

theorem free3_count_le_ubBase21 {S : Nat → Bool} (hS : Free3 S) (a : Nat) (ha : a ≤ 21) :
    countBool S a ≤ ubBase21 a := by
  match a with
  | 0 => exact countBool_le S 0
  | 1 => exact countBool_le S 1
  | 2 => exact countBool_le S 2
  | 3 => exact free3_count_3_le_2 hS
  | 4 => exact free3_count_4_le_3 hS
  | 5 => exact Nat.le_trans (countBool_mono (by decide : 5 ≤ 8)) (free3_count_8_le_4 hS)
  | 6 => exact Nat.le_trans (countBool_mono (by decide : 6 ≤ 8)) (free3_count_8_le_4 hS)
  | 7 => exact Nat.le_trans (countBool_mono (by decide : 7 ≤ 8)) (free3_count_8_le_4 hS)
  | 8 => exact free3_count_8_le_4 hS
  | 9 => exact Nat.le_trans (countBool_mono (by decide : 9 ≤ 10)) (free3_count_10_le_5 hS)
  | 10 => exact free3_count_10_le_5 hS
  | 11 => exact Nat.le_trans (countBool_mono (by decide : 11 ≤ 12)) (free3_count_12_le_6 hS)
  | 12 => exact free3_count_12_le_6 hS
  | 13 => exact free3_count_13_le_7 hS
  | 14 => exact Nat.le_trans (countBool_mono (by decide : 14 ≤ 19)) (free3_count_19_le_8 hS)
  | 15 => exact Nat.le_trans (countBool_mono (by decide : 15 ≤ 19)) (free3_count_19_le_8 hS)
  | 16 => exact Nat.le_trans (countBool_mono (by decide : 16 ≤ 19)) (free3_count_19_le_8 hS)
  | 17 => exact Nat.le_trans (countBool_mono (by decide : 17 ≤ 19)) (free3_count_19_le_8 hS)
  | 18 => exact Nat.le_trans (countBool_mono (by decide : 18 ≤ 19)) (free3_count_19_le_8 hS)
  | 19 => exact free3_count_19_le_8 hS
  | 20 => exact Nat.le_trans (countBool_mono (by decide : 20 ≤ 21)) (free3_count_21_le_9 hS)
  | 21 => exact free3_count_21_le_9 hS
  | a + 22 => omega


/-- Subadditive decomposition over blocks of length 21: `countBool S a ≤ 9 * (a / 21) + ubBase21 (a % 21)`. -/
theorem free3_count_div21 :
    ∀ a, ∀ {S : Nat → Bool}, Free3 S → countBool S a ≤ 9 * (a / 21) + ubBase21 (a % 21) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro S hS
    by_cases hlt : a < 21
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.mul_zero, Nat.zero_add]
      exact free3_count_le_ubBase21 hS a (by omega)
    · have hsplit := countBool_add S 21 (a - 21)
      rw [show 21 + (a - 21) = a by omega] at hsplit
      have h1 := free3_count_21_le_9 hS
      have h2 := ih (a - 21) (by omega) (free3_shift hS 21)
      have hdiv : a / 21 = 1 + (a - 21) / 21 := by omega
      have hmod : a % 21 = (a - 21) % 21 := by omega
      rw [hdiv, hmod]
      omega

/-- Exact upper bound `9 * countBool S a ≤ 2 * (2 * a - 1)` for EVERY `a ≥ 126`! -/
theorem free3_stanley_density_all_ge_126 {S : Nat → Bool} (hS : Free3 S) {a : Nat} (ha : 126 ≤ a) :
    9 * countBool S a ≤ 2 * (2 * a - 1) := by
  have hdiv := free3_count_div21 a hS
  have hrem_bound : ∀ r, r < 21 → 9 * ubBase21 r ≤ 4 * r + 16 := by
    intro r hr
    have hchk : allBelow 21 (fun i => decide (9 * ubBase21 i ≤ 4 * i + 16)) = true := by decide
    exact of_decide_eq_true (allBelow_sound hchk r hr)
  have hr := hrem_bound (a % 21) (Nat.mod_lt a (by decide))
  have hq : 6 ≤ a / 21 := by omega
  have hdecomp : a = 21 * (a / 21) + a % 21 := (Nat.div_add_mod a 21).symm
  omega



def bestSplitSmall : Nat → Nat
  | 22 => 1
  | 23 => 1
  | 24 => 3
  | 25 => 1
  | 26 => 7
  | 27 => 8
  | 28 => 1
  | 29 => 8
  | 30 => 1
  | 31 => 10
  | 32 => 1
  | 33 => 12
  | 34 => 1
  | 35 => 8
  | 36 => 17
  | 37 => 18
  | 38 => 19
  | 39 => 1
  | 40 => 19
  | 41 => 1
  | 42 => 21
  | 43 => 1
  | 44 => 1
  | 45 => 3
  | 46 => 8
  | 47 => 1
  | 48 => 8
  | 49 => 1
  | 50 => 8
  | 51 => 1
  | 52 => 10
  | 53 => 1
  | 54 => 8
  | 55 => 17
  | 56 => 18
  | 57 => 19
  | 58 => 1
  | 59 => 19
  | 60 => 1
  | 61 => 19
  | 62 => 1
  | 63 => 21
  | 64 => 1
  | 65 => 8
  | 66 => 1
  | 67 => 8
  | 68 => 1
  | 69 => 8
  | 70 => 1
  | 71 => 8
  | 72 => 1
  | 73 => 8
  | 74 => 17
  | 75 => 18
  | 76 => 19
  | 77 => 1
  | 78 => 19
  | 79 => 1
  | 80 => 19
  | 81 => 1
  | 82 => 19
  | 83 => 1
  | 84 => 8
  | 85 => 1
  | 86 => 8
  | 87 => 1
  | 88 => 8
  | 89 => 1
  | 90 => 8
  | 91 => 1
  | 92 => 8
  | 93 => 17
  | 94 => 18
  | 95 => 19
  | 96 => 1
  | 97 => 19
  | 98 => 1
  | 99 => 19
  | 100 => 1
  | 101 => 19
  | 102 => 1
  | 103 => 8
  | 104 => 1
  | 105 => 8
  | 106 => 1
  | 107 => 8
  | 108 => 1
  | 109 => 8
  | 110 => 1
  | 111 => 8
  | 112 => 17
  | 113 => 18
  | 114 => 19
  | 115 => 1
  | 116 => 19
  | 117 => 1
  | 118 => 19
  | 119 => 1
  | 120 => 19
  | 121 => 1
  | 122 => 8
  | 123 => 1
  | 124 => 8
  | 125 => 1
  | _ => 21

def bestSplit (a : Nat) : Nat :=
  if a < 126 then bestSplitSmall a else 21

theorem bestSplit_bounds (a : Nat) (h1 : 21 < a) : 1 ≤ bestSplit a ∧ bestSplit a ≤ 21 ∧ bestSplit a < a := by
  by_cases hlt : a < 126
  · have hchk : allBelow 126 (fun i => if i ≤ 21 then true else decide (1 ≤ bestSplit i ∧ bestSplit i ≤ 21 ∧ bestSplit i < i)) = true := by decide
    have hi := allBelow_sound hchk a hlt
    have hnot : ¬ (a ≤ 21) := by omega
    simp only [hnot, ite_false] at hi
    exact of_decide_eq_true hi
  · have heq : bestSplit a = 21 := by
      unfold bestSplit
      simp [hlt]
    omega

def ubDPFuel : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
    if a ≤ 21 then ubBase21 a
    else ubBase21 (bestSplit a) + ubDPFuel fuel (a - bestSplit a)

def ubDP (a : Nat) : Nat := ubDPFuel a a

theorem free3_count_le_ubDPFuel : ∀ fuel a, ∀ {S : Nat → Bool}, Free3 S → countBool S a ≤ ubDPFuel fuel a := by
  intro fuel
  induction fuel with
  | zero => intro a S _; exact countBool_le S a
  | succ fuel ih =>
    intro a S hS
    unfold ubDPFuel
    by_cases hle : a ≤ 21
    · simp only [hle, ite_true]
      exact free3_count_le_ubBase21 hS a hle
    · simp only [hle, ite_false]
      have hb := bestSplit_bounds a (by omega)
      have hsplit := countBool_add S (bestSplit a) (a - bestSplit a)
      rw [show bestSplit a + (a - bestSplit a) = a by omega] at hsplit
      have h1 := free3_count_le_ubBase21 hS (bestSplit a) hb.2.1
      have h2 := ih (a - bestSplit a) (free3_shift hS (bestSplit a))
      omega

theorem free3_count_le_ubDP (a : Nat) {S : Nat → Bool} (hS : Free3 S) : countBool S a ≤ ubDP a :=
  free3_count_le_ubDPFuel a a hS


private def coveredStanley (b q : Nat) : Bool :=
  decide (b ≤ 1 ∧ 1 ≤ q) || decide (9 * b ≤ 2 * q) ||
  decide (b ≤ 2 ∧ 3 ≤ q) || decide (b ≤ 3 ∧ 7 ≤ q) || decide (b ≤ 4 ∧ 9 ≤ q) || decide (b ≤ 5 ∧ 17 ≤ q) || decide (b ≤ 6 ∧ 21 ≤ q) || decide (b ≤ 7 ∧ 25 ≤ q) || decide (b ≤ 8 ∧ 27 ≤ q) || decide (b ≤ 9 ∧ 39 ≤ q) || decide (b ≤ 10 ∧ 43 ≤ q) || decide (b ≤ 11 ∧ 45 ≤ q) || decide (b ≤ 12 ∧ 49 ≤ q) || decide (b ≤ 13 ∧ 55 ≤ q) || decide (b ≤ 14 ∧ 59 ≤ q) || decide (b ≤ 15 ∧ 63 ≤ q) || decide (b ≤ 16 ∧ 67 ≤ q) || decide (b ≤ 19 ∧ 85 ≤ q) || decide (b ≤ 20 ∧ 87 ≤ q) || decide (b ≤ 21 ∧ 93 ≤ q) || decide (b ≤ 22 ∧ 97 ≤ q) || decide (b ≤ 23 ∧ 101 ≤ q) || decide (b ≤ 24 ∧ 105 ≤ q) || decide (b ≤ 31 ∧ 139 ≤ q) || decide (b ≤ 32 ∧ 143 ≤ q)

private theorem F160_137_of_coveredStanley {d x b q : Nat} (hd : 0 < d)
    (hcov : coveredStanley b q = true) :
    b * F160_137 d x ≤ F160_137 d (q * x) :=
  if h1 : b ≤ 1 ∧ 1 ≤ q then by
    have hstep1 : b * F160_137 d x ≤ 1 * F160_137 d x := Nat.mul_le_mul_right _ h1.1
    have hstep2 : F160_137 d x ≤ F160_137 d (q * x) :=
      F160_137_mono hd (by have := Nat.mul_le_mul_right x h1.2; simpa using this)
    omega
  else if hcap : 9 * b ≤ 2 * q then
    F160_137_cap hd hcap
  else if h_2_3 : b ≤ 2 ∧ 3 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_2_3.1) (Nat.le_trans (F160_137_lift_stanley_2_3 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_2_3.2)))
  else if h_3_7 : b ≤ 3 ∧ 7 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_3_7.1) (Nat.le_trans (F160_137_lift_stanley_3_7 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_3_7.2)))
  else if h_4_9 : b ≤ 4 ∧ 9 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_4_9.1) (Nat.le_trans (F160_137_lift_stanley_4_9 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_4_9.2)))
  else if h_5_17 : b ≤ 5 ∧ 17 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_5_17.1) (Nat.le_trans (F160_137_lift_stanley_5_17 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_5_17.2)))
  else if h_6_21 : b ≤ 6 ∧ 21 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_6_21.1) (Nat.le_trans (F160_137_lift_stanley_6_21 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_6_21.2)))
  else if h_7_25 : b ≤ 7 ∧ 25 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_7_25.1) (Nat.le_trans (F160_137_lift_stanley_7_25 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_7_25.2)))
  else if h_8_27 : b ≤ 8 ∧ 27 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_8_27.1) (Nat.le_trans (F160_137_lift_stanley_8_27 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_8_27.2)))
  else if h_9_39 : b ≤ 9 ∧ 39 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_9_39.1) (Nat.le_trans (F160_137_lift_stanley_9_39 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_9_39.2)))
  else if h_10_43 : b ≤ 10 ∧ 43 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_10_43.1) (Nat.le_trans (F160_137_lift_stanley_10_43 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_10_43.2)))
  else if h_11_45 : b ≤ 11 ∧ 45 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_11_45.1) (Nat.le_trans (F160_137_lift_stanley_11_45 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_11_45.2)))
  else if h_12_49 : b ≤ 12 ∧ 49 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_12_49.1) (Nat.le_trans (F160_137_lift_stanley_12_49 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_12_49.2)))
  else if h_13_55 : b ≤ 13 ∧ 55 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_13_55.1) (Nat.le_trans (F160_137_lift_stanley_13_55 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_13_55.2)))
  else if h_14_59 : b ≤ 14 ∧ 59 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_14_59.1) (Nat.le_trans (F160_137_lift_stanley_14_59 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_14_59.2)))
  else if h_15_63 : b ≤ 15 ∧ 63 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_15_63.1) (Nat.le_trans (F160_137_lift_stanley_15_63 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_15_63.2)))
  else if h_16_67 : b ≤ 16 ∧ 67 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_16_67.1) (Nat.le_trans (F160_137_lift_stanley_16_67 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_16_67.2)))
  else if h_19_85 : b ≤ 19 ∧ 85 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_19_85.1) (Nat.le_trans (F160_137_lift_stanley_19_85 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_19_85.2)))
  else if h_20_87 : b ≤ 20 ∧ 87 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_20_87.1) (Nat.le_trans (F160_137_lift_stanley_20_87 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_20_87.2)))
  else if h_21_93 : b ≤ 21 ∧ 93 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_21_93.1) (Nat.le_trans (F160_137_lift_stanley_21_93 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_21_93.2)))
  else if h_22_97 : b ≤ 22 ∧ 97 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_22_97.1) (Nat.le_trans (F160_137_lift_stanley_22_97 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_22_97.2)))
  else if h_23_101 : b ≤ 23 ∧ 101 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_23_101.1) (Nat.le_trans (F160_137_lift_stanley_23_101 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_23_101.2)))
  else if h_24_105 : b ≤ 24 ∧ 105 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_24_105.1) (Nat.le_trans (F160_137_lift_stanley_24_105 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_24_105.2)))
  else if h_31_139 : b ≤ 31 ∧ 139 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_31_139.1) (Nat.le_trans (F160_137_lift_stanley_31_139 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_31_139.2)))
  else if h_32_143 : b ≤ 32 ∧ 143 ≤ q then
    Nat.le_trans (Nat.mul_le_mul_right _ h_32_143.1) (Nat.le_trans (F160_137_lift_stanley_32_143 hd) (F160_137_mono hd (Nat.mul_le_mul_right x h_32_143.2)))
  else by
    exfalso
    unfold coveredStanley at hcov
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with (((((((((((((((((((((((h1' | hcap') | hp0) | hp1) | hp2) | hp3) | hp4) | hp5) | hp6) | hp7) | hp8) | hp9) | hp10) | hp11) | hp12) | hp13) | hp14) | hp15) | hp16) | hp17) | hp18) | hp19) | hp20) | hp21) | hp22
    · exact h1 h1'
    · exact hcap hcap'
    · exact h_2_3 hp0
    · exact h_3_7 hp1
    · exact h_4_9 hp2
    · exact h_5_17 hp3
    · exact h_6_21 hp4
    · exact h_7_25 hp5
    · exact h_8_27 hp6
    · exact h_9_39 hp7
    · exact h_10_43 hp8
    · exact h_11_45 hp9
    · exact h_12_49 hp10
    · exact h_13_55 hp11
    · exact h_14_59 hp12
    · exact h_15_63 hp13
    · exact h_16_67 hp14
    · exact h_19_85 hp15
    · exact h_20_87 hp16
    · exact h_21_93 hp17
    · exact h_22_97 hp18
    · exact h_23_101 hp19
    · exact h_24_105 hp20
    · exact h_31_139 hp21
    · exact h_32_143 hp22

set_option maxHeartbeats 4000000 in
private theorem all_lt_126_covered :
    allBelow 126 (fun a => if a == 0 then true else coveredStanley (ubDP a) (2 * a - 1)) = true := by
  decide

/-- **Universal Sharp Stanley-Lift Closure for `F160_137` (`∀ a ≥ 1, d > 0, x, Free3 S`):**
    `countBool S a * F160_137 d x ≤ F160_137 d ((2 * a - 1) * x)`. -/
theorem F160_137_all_stanley_lifts {S : Nat → Bool} (hS : Free3 S) {a d : Nat}
    (ha : 1 ≤ a) (hd : 0 < d) (x : Nat) :
    countBool S a * F160_137 d x ≤ F160_137 d ((2 * a - 1) * x) := by
  by_cases hlt : a < 126
  · have hcov := allBelow_sound all_lt_126_covered a hlt
    have hne : (a == 0) = false := by cases a with | zero => omega | succ _ => rfl
    rw [hne] at hcov
    simp only [Bool.false_eq_true, ite_false] at hcov
    exact Nat.le_trans (Nat.mul_le_mul_right _ (free3_count_le_ubDP a hS))
      (F160_137_of_coveredStanley hd hcov)
  · have hcap : 9 * countBool S a ≤ 2 * (2 * a - 1) :=
      free3_stanley_density_all_ge_126 hS (by omega : 126 ≤ a)
    exact F160_137_cap hd hcap

/-- **Universal Interval Product-Lift Closure for `F160_137` (`∀ a ≥ 1, d > 0, x, Free3 S`):**
    `countBool S a * F160_137 d x ≤ F160_137 d (2 * a * x)`. -/
theorem F160_137_all_interval_lifts {S : Nat → Bool} (hS : Free3 S) {a d : Nat}
    (ha : 1 ≤ a) (hd : 0 < d) (x : Nat) :
    countBool S a * F160_137 d x ≤ F160_137 d (2 * a * x) :=
  Nat.le_trans (F160_137_all_stanley_lifts hS ha hd x)
    (F160_137_mono hd (Nat.mul_le_mul_right x (by omega)))

/-! ### Constructive Proof of the Asymmetric Mod-3 Lift for True 3-AP-Free Sets (`∀ x, y`, NO `y ≤ x`!) -/

/-- Explicit mod-3 asymmetric packing of `A` on `[0, x)` (residues `0, 1 mod 3` in `[0, 3x)`)
    and `B` on `[0, y)` (residue `2 mod 3` in `[6x, 6x + 3y)`). -/
def asymMod3Set (A B : Nat → Bool) (x y z : Nat) : Bool :=
  if z < 3 * x then
    if z % 3 == 0 then A (z / 3)
    else if z % 3 == 1 then A (z / 3)
    else false
  else if 6 * x ≤ z ∧ z < 6 * x + 3 * y then
    if z % 3 == 2 then B ((z - 6 * x) / 3)
    else false
  else false

theorem asymMod3Set_free3 {A B : Nat → Bool} (hA : Free3 A) (hB : Free3 B) (x y : Nat) :
    Free3 (asymMod3Set A B x y) := by
  intro a d hd h0 h1 h2
  -- Analyze residues modulo 3! Notice a, a+d, a+2d either all share the same residue mod 3
  -- (so 3 ∣ d), OR have all three distinct residues {0, 1, 2} mod 3!
  have hcases : (a % 3 = (a + d) % 3 ∧ a % 3 = (a + 2 * d) % 3) ∨
      (a % 3 ≠ (a + d) % 3 ∧ a % 3 ≠ (a + 2 * d) % 3 ∧ (a + d) % 3 ≠ (a + 2 * d) % 3) := by
    omega
  rcases hcases with ⟨heq1, heq2⟩ | ⟨hne1, hne2, hne3⟩
  · -- Same residue mod 3 => d % 3 = 0!
    have hd3 : d % 3 = 0 := by omega
    have hqpos : 0 < d / 3 := by omega
    by_cases hr2 : a % 3 = 2
    · -- All three have residue 2 mod 3 => all three lie in [6x, 6x+3y)!
      have hge0 : 6 * x ≤ a ∧ a < 6 * x + 3 * y ∧ B ((a - 6 * x) / 3) = true := by
        unfold asymMod3Set at h0
        split at h0
        · simp [hr2] at h0
        · split at h0
          · rename_i hrg; simp [hr2] at h0; exact ⟨hrg.1, hrg.2, h0⟩
          · contradiction
      have hge1 : 6 * x ≤ a + d ∧ a + d < 6 * x + 3 * y ∧ B ((a + d - 6 * x) / 3) = true := by
        unfold asymMod3Set at h1
        have hr2' : (a + d) % 3 = 2 := by omega
        split at h1
        · simp [hr2'] at h1
        · split at h1
          · rename_i hrg; simp [hr2'] at h1; exact ⟨hrg.1, hrg.2, h1⟩
          · contradiction
      have hge2 : 6 * x ≤ a + 2 * d ∧ a + 2 * d < 6 * x + 3 * y ∧ B ((a + 2 * d - 6 * x) / 3) = true := by
        unfold asymMod3Set at h2
        have hr2'' : (a + 2 * d) % 3 = 2 := by omega
        split at h2
        · simp [hr2''] at h2
        · split at h2
          · rename_i hrg; simp [hr2''] at h2; exact ⟨hrg.1, hrg.2, h2⟩
          · contradiction
      apply hB ((a - 6 * x) / 3) (d / 3) hqpos hge0.2.2
      · rw [show (a - 6 * x) / 3 + d / 3 = (a + d - 6 * x) / 3 by omega]; exact hge1.2.2
      · rw [show (a - 6 * x) / 3 + 2 * (d / 3) = (a + 2 * d - 6 * x) / 3 by omega]; exact hge2.2.2
    · -- All three have residue 0 or 1 mod 3 => all three lie in [0, 3x)!
      have getA : ∀ z, z % 3 ≠ 2 → asymMod3Set A B x y z = true → z < 3 * x ∧ A (z / 3) = true := by
        intro z hz hmem
        unfold asymMod3Set at hmem
        split at hmem
        · rename_i hlt
          by_cases hz0 : z % 3 = 0
          · simp [hz0] at hmem; exact ⟨hlt, hmem⟩
          · have hz1 : z % 3 = 1 := by omega
            simp [hz1] at hmem; exact ⟨hlt, hmem⟩
        · split at hmem
          · have hneq : (z % 3 == 2) = false := by cases h : z % 3 == 2 <;> simp_all
            rw [hneq] at hmem; contradiction
          · contradiction
      have ha0 := getA a hr2 h0
      have ha1 := getA (a + d) (by omega) h1
      have ha2 := getA (a + 2 * d) (by omega) h2
      apply hA (a / 3) (d / 3) hqpos ha0.2
      · rw [show a / 3 + d / 3 = (a + d) / 3 by omega]; exact ha1.2
      · rw [show a / 3 + 2 * (d / 3) = (a + 2 * d) / 3 by omega]; exact ha2.2
  · -- All three residues distinct => exactly one is ≡ 2 mod 3 (hence ≥ 6x) and the other two are < 3x!
    have inB : ∀ z, z % 3 = 2 → asymMod3Set A B x y z = true → 6 * x ≤ z := by
      intro z hz hmem
      unfold asymMod3Set at hmem
      split at hmem
      · simp [hz] at hmem
      · split at hmem
        · rename_i hrg; exact hrg.1
        · contradiction
    have inA : ∀ z, z % 3 ≠ 2 → asymMod3Set A B x y z = true → z < 3 * x := by
      intro z hz hmem
      unfold asymMod3Set at hmem
      split at hmem
      · assumption
      · split at hmem
        · have hneq : (z % 3 == 2) = false := by cases h : z % 3 == 2 <;> simp_all
          rw [hneq] at hmem; contradiction
        · contradiction
    by_cases h02 : a % 3 = 2
    · have := inB a h02 h0
      have := inA (a + d) (by omega) h1
      omega
    · by_cases h12 : (a + d) % 3 = 2
      · have := inB (a + d) h12 h1
        have := inA (a + 2 * d) (by omega) h2
        omega
      · have h22 : (a + 2 * d) % 3 = 2 := by omega
        have := inB (a + 2 * d) h22 h2
        have := inA a h02 h0
        have := inA (a + d) h12 h1
        omega

private theorem countBool_asym_prefix (A B : Nat → Bool) (x y : Nat) :
    ∀ t, t ≤ x → countBool (asymMod3Set A B x y) (3 * t) = 2 * countBool A t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro htx
    have h0 : asymMod3Set A B x y (3 * t) = A t := by
      unfold asymMod3Set
      have hlt : 3 * t < 3 * x := by omega
      have hm : (3 * t) % 3 = 0 := by omega
      have hd : (3 * t) / 3 = t := by omega
      simp [hlt, hm, hd]
    have h1 : asymMod3Set A B x y (3 * t + 1) = A t := by
      unfold asymMod3Set
      have hlt : 3 * t + 1 < 3 * x := by omega
      have hm : (3 * t + 1) % 3 = 1 := by omega
      have hd : (3 * t + 1) / 3 = t := by omega
      simp [hlt, hm, hd]
    have h2 : asymMod3Set A B x y (3 * t + 2) = false := by
      unfold asymMod3Set
      have hlt : 3 * t + 2 < 3 * x := by omega
      have hm : (3 * t + 2) % 3 = 2 := by omega
      simp [hlt, hm]
    have h3 : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [h3]
    change countBool (asymMod3Set A B x y) (3 * t) +
      (if asymMod3Set A B x y (3 * t) then 1 else 0) +
      (if asymMod3Set A B x y (3 * t + 1) then 1 else 0) +
      (if asymMod3Set A B x y (3 * t + 2) then 1 else 0) =
      2 * (countBool A t + if A t then 1 else 0)
    rw [ih (by omega), h0, h1, h2]
    cases A t <;> simp <;> omega

private theorem countBool_asym_gap (A B : Nat → Bool) (x y : Nat) :
    ∀ k, k ≤ 3 * x → countBool (asymMod3Set A B x y) (3 * x + k) = countBool (asymMod3Set A B x y) (3 * x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Nat.add_succ, countBool, ih (by omega)]
    have hf : asymMod3Set A B x y (3 * x + k) = false := by
      unfold asymMod3Set
      have h1 : ¬ (3 * x + k < 3 * x) := by omega
      have h2 : ¬ (6 * x ≤ 3 * x + k ∧ 3 * x + k < 6 * x + 3 * y) := by omega
      simp [h1, h2]
    rw [hf]; simp

private theorem countBool_asym_tail (A B : Nat → Bool) (x y : Nat) :
    ∀ t, t ≤ y → countBool (asymMod3Set A B x y) (6 * x + 3 * t) =
      countBool (asymMod3Set A B x y) (6 * x) + countBool B t := by
  intro t
  induction t with
  | zero => intro _; simp [countBool]
  | succ t ih =>
    intro hty
    have h0 : asymMod3Set A B x y (6 * x + 3 * t) = false := by
      unfold asymMod3Set
      have h1 : ¬ (6 * x + 3 * t < 3 * x) := by omega
      have hm : (6 * x + 3 * t) % 3 = 0 := by omega
      simp [h1, hm]
    have h1 : asymMod3Set A B x y (6 * x + 3 * t + 1) = false := by
      unfold asymMod3Set
      have h1 : ¬ (6 * x + 3 * t + 1 < 3 * x) := by omega
      have hm : (6 * x + 3 * t + 1) % 3 = 1 := by omega
      simp [h1, hm]
    have h2 : asymMod3Set A B x y (6 * x + 3 * t + 2) = B t := by
      unfold asymMod3Set
      have h1 : ¬ (6 * x + 3 * t + 2 < 3 * x) := by omega
      have hrg : 6 * x ≤ 6 * x + 3 * t + 2 ∧ 6 * x + 3 * t + 2 < 6 * x + 3 * y := by omega
      have hm : (6 * x + 3 * t + 2) % 3 = 2 := by omega
      have hd : (6 * x + 3 * t + 2 - 6 * x) / 3 = t := by omega
      simp [h1, hrg, hm, hd]
    rw [show 6 * x + 3 * (t + 1) = 6 * x + 3 * t + 3 by omega]
    change countBool (asymMod3Set A B x y) (6 * x + 3 * t) +
      (if asymMod3Set A B x y (6 * x + 3 * t) then 1 else 0) +
      (if asymMod3Set A B x y (6 * x + 3 * t + 1) then 1 else 0) +
      (if asymMod3Set A B x y (6 * x + 3 * t + 2) then 1 else 0) =
      countBool (asymMod3Set A B x y) (6 * x) + (countBool B t + if B t then 1 else 0)
    rw [ih (by omega), h0, h1, h2]
    cases B t <;> simp <;> omega

/-- **True Combinatorial Asymmetric Mod-3 Lift (`∀ x, y`, NO `y ≤ x` restriction!):**
    For ANY 3-AP-free sets `A` on `[0, x)` and `B` on `[0, y)`, there exists an explicit
    3-AP-free set `C` on `[0, 6*x + 3*y)` of size `2 * |A| + |B|`. -/
theorem free3_asym_mod3_true {A B : Nat → Bool} (hA : Free3 A) (hB : Free3 B) (x y : Nat) :
    Free3 (asymMod3Set A B x y) ∧
    countBool (asymMod3Set A B x y) (6 * x + 3 * y) = 2 * countBool A x + countBool B y := by
  refine ⟨asymMod3Set_free3 hA hB x y, ?_⟩
  rw [countBool_asym_tail A B x y y (Nat.le_refl y)]
  have hgap := countBool_asym_gap A B x y (3 * x) (Nat.le_refl _)
  rw [show 3 * x + 3 * x = 6 * x by omega] at hgap
  rw [hgap, countBool_asym_prefix A B x y x (Nat.le_refl x)]

end ZeroGapDoubling160
