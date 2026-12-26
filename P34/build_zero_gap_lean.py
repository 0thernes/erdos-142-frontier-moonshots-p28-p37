"""Build the blazing-fast zero-Mathlib Lean 4.35.0 project `ZeroGapDoubling160`!
Uses O(1) sliding-list pure-kernel `rfl`/`decide` on `Nat.ble` (zero binary-tree lookups,
zero modulo inside inner loops, zero thunking, zero `native_decide`, zero `Classical.choice`,
strictly `[propext, Quot.sound]`).
"""
import json
from pathlib import Path

BASE = Path(r"L:\Erdos 142\04_Research_Campaigns\20_Dec16_Eight_Frontier_Moonshots\P34_Doubling_5_4_Attack")
LIB = BASE / "ZeroGapDoubling160"
LIB.mkdir(parents=True, exist_ok=True)

# 1. Toolchain & lakefile
tc = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lab\omni_sharp_doubling_104_89\lean-toolchain").read_text(encoding="utf-8")
(BASE / "lean-toolchain").write_text(tc, encoding="utf-8")
(BASE / "lakefile.toml").write_text("""name = "ZeroGapDoubling160"
version = "1.0.0"
defaultTargets = ["ZeroGapDoubling160"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[lean_lib]]
name = "ZeroGapDoubling160"
""", encoding="utf-8")

# 2. PeriodicPWL.lean (preserve exact interface + add choice-free List/Nat.ble helpers)
pwl_src = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lab\omni_sharp_doubling_104_89\SharpDoublingBarrier\PeriodicPWL.lean").read_text(encoding="utf-8")
pwl_src = pwl_src.replace("namespace SharpDoublingBarrier", "namespace ZeroGapDoubling160")
pwl_src = pwl_src.replace("end SharpDoublingBarrier", """
/-! ### Fast Pure-Kernel `Nat.ble` and Sliding-List Helpers (Zero Choice, Zero `native_decide`) -/

theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

theorem list_getD_append_left : ∀ (l1 l2 : List Nat) (k : Nat),
    k < l1.length → (l1 ++ l2).getD k 0 = l1.getD k 0
  | [], _, _, hk => by cases hk
  | _ :: _, _, 0, _ => rfl
  | _ :: t, l2, k + 1, hk => list_getD_append_left t l2 k (Nat.lt_of_succ_lt_succ hk)

theorem list_getD_append_right : ∀ (l1 l2 : List Nat) (k : Nat),
    l1.length ≤ k → (l1 ++ l2).getD k 0 = l2.getD (k - l1.length) 0
  | [], l2, k, _ => by simp
  | _ :: _, _, 0, hk => by cases hk
  | _ :: t, l2, k + 1, hk => by
    change (t ++ l2).getD k 0 = l2.getD (k + 1 - (t.length + 1)) 0
    rw [show k + 1 - (t.length + 1) = k - t.length by omega]
    exact list_getD_append_right t l2 k (Nat.le_of_succ_le_succ hk)

theorem list_getD_drop : ∀ (l : List Nat) (n k : Nat),
    (l.drop n).getD k 0 = l.getD (n + k) 0
  | l, 0, k => by simp
  | [], n + 1, k => by simp [List.getD]
  | _ :: t, n + 1, k => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact list_getD_drop t n k

end ZeroGapDoubling160""")
(LIB / "PeriodicPWL.lean").write_text(pwl_src, encoding="utf-8")

# 3. Load profile_160_137.json
p = json.loads((BASE / "profile_160_137.json").read_text(encoding="utf-8"))
M, P, A, G = p["M"], p["P"], p["A"], p["G"]
assert M == 162 and P == 324 and A == 179200 and G[0] == 0 and G[P] == 0 and G[M] == 20684160
g_vals = G[:P]

# 4. Compute Pareto Stanley lifts and extra cyclic lifts
ub = [i for i in range(130)]
for k, v in {0:0, 1:1, 2:2, 3:2, 4:3, 5:4, 8:4, 10:5, 12:6, 13:7, 19:8, 21:9}.items():
    ub[k] = min(ub[k], v)
for _ in range(8):
    for n in range(1, 130):
        if n + 1 < 130: ub[n] = min(ub[n], ub[n + 1])
        for a in range(1, n): ub[n] = min(ub[n], ub[a] + ub[n - a])

raw_stanley = [(ub[a], 2 * a - 1) for a in range(2, 126) if 9 * ub[a] > 4 * a - 2]
pareto = []
for b, q in raw_stanley:
    if not any((b2 >= b and q2 <= q and (b2 > b or q2 < q)) for b2, q2 in raw_stanley):
        if (b, q) not in pareto:
            pareto.append((b, q))

CYCLIC_ALL = [
    (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 9),
    (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (5, 15), (5, 16), (6, 17),
    (6, 18), (6, 19), (6, 20), (6, 21), (7, 22), (7, 23), (8, 26), (8, 27), (10, 37)
]
extra_cyclic = [pair for pair in CYCLIC_ALL if 9 * pair[0] > 2 * pair[1] and not any(b2 >= pair[0] and q2 <= pair[1] for b2, q2 in pareto)]
extra_cyclic_pareto = []
for b, m in extra_cyclic:
    if not any((b2 >= b and m2 <= m and (b2 > b or m2 < m)) for b2, m2 in extra_cyclic):
        if (b, m) not in extra_cyclic_pareto:
            extra_cyclic_pareto.append((b, m))

# Format gList nicely (12 numbers per line)
rows = []
for i in range(0, len(g_vals), 12):
    rows.append("  " + ", ".join(str(x) for x in g_vals[i:i+12]))
g_list_lit = "[\n" + ",\n".join(rows) + "\n]"

# 5. Write Profile160.lean with O(1) sliding-list checkers
profile_lean = f"""import ZeroGapDoubling160.PeriodicPWL

namespace ZeroGapDoubling160

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def gList : List Nat := {g_list_lit}

def gList2 : List Nat := gList ++ gList
def gList4 : List Nat := gList2 ++ gList2

def g160_137 (i : Nat) : Nat := gList.getD i 0

def prof160_137 : Profile where
  M := 162
  A := 179200
  G := g160_137
  hM := by decide
  hG0 := by rfl
  hGP := by rfl

abbrev F160_137 (d x : Nat) : Nat := prof160_137.F d x

theorem gList_len : gList.length = 324 := by rfl
theorem gList2_len : gList2.length = 648 := by unfold gList2; rw [List.length_append, gList_len]

theorem gList2_getD {{k : Nat}} (hk : k < 648) : gList2.getD k 0 = prof160_137.Gmod k := by
  unfold gList2 Profile.Gmod prof160_137 Profile.P g160_137
  change (gList ++ gList).getD k 0 = gList.getD (k % 324) 0
  by_cases h : k < 324
  · rw [list_getD_append_left gList gList k (by rw [gList_len]; exact h), Nat.mod_eq_of_lt h]
  · rw [list_getD_append_right gList gList k (by rw [gList_len]; omega), gList_len,
        show k % 324 = k - 324 by omega]

theorem gList4_getD {{k : Nat}} (hk : k < 1296) : gList4.getD k 0 = prof160_137.Gmod k := by
  unfold gList4
  by_cases h : k < 648
  · rw [list_getD_append_left gList2 gList2 k (by rw [gList2_len]; exact h), gList2_getD h]
  · rw [list_getD_append_right gList2 gList2 k (by rw [gList2_len]; omega), gList2_len]
    have h2 := gList2_getD (k := k - 648) (by omega)
    rw [h2]
    unfold Profile.Gmod Profile.P prof160_137 g160_137
    change gList.getD ((k - 648) % 324) 0 = gList.getD (k % 324) 0
    rw [show (k - 648) % 324 = k % 324 by omega]

theorem F160_137_zero (d : Nat) : F160_137 d 0 = 0 := prof160_137.F_zero d

theorem F160_137_d (d : Nat) (hd : 0 < d) : F160_137 d d = 49714560 * d := by
  have h := prof160_137.F_d d hd
  have hc : prof160_137.A * prof160_137.M + prof160_137.G prof160_137.M = 49714560 := by rfl
  rw [hc] at h; exact h

theorem F160_137_2d (d : Nat) : F160_137 d (2 * d) = 58060800 * d := by
  have h := prof160_137.F_2d d
  have hc : 2 * prof160_137.A * prof160_137.M = 58060800 := by rfl
  rw [hc] at h; exact h

/-- **Exact zero-gap ratio `160/137` for every scale `d > 0`.** -/
theorem F160_137_ratio (d : Nat) (hd : 0 < d) :
    137 * F160_137 d (2 * d) = 160 * F160_137 d d := by
  rw [F160_137_2d d, F160_137_d d hd]; omega

theorem prof160_137_mono_ok : checkMono prof160_137 = true := by rfl

theorem F160_137_mono {{d x y : Nat}} (hd : 0 < d) (hxy : x ≤ y) :
    F160_137 d x ≤ F160_137 d y :=
  prof160_137.mono (checkMono_sound prof160_137 prof160_137_mono_ok) hd hxy

theorem prof160_137_cap_ok : checkCap prof160_137 9 2 = true := by rfl

/-- Universal slope cap `9 * b ≤ 2 * q → b * F160_137 d x ≤ F160_137 d (q * x)`. -/
theorem F160_137_cap {{d x q b : Nat}} (hd : 0 < d) (h : 9 * b ≤ 2 * q) :
    b * F160_137 d x ≤ F160_137 d (q * x) :=
  prof160_137.universal_lift 9 2 (checkCap_sound prof160_137 9 2 prof160_137_cap_ok)
    (by decide) (by decide) hd h x

/-! ### 1. O(1) Sliding-List Pure-Kernel Subadditivity Certification (`P = 324`) -/

private def subWalkInner (gi : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | gj :: rj, gk :: rk => Nat.ble gk (gi + gj) && subWalkInner gi rj rk
  | _ :: _, [] => false

private theorem subWalkInner_sound {{gi : Nat}} : ∀ {{l1 l2 : List Nat}},
    subWalkInner gi l1 l2 = true → ∀ j, j < l1.length → l2.getD j 0 ≤ gi + l1.getD j 0
  | [], _, _, _, hj => by cases hj
  | _ :: _, [], h, _, _ => by cases h
  | gj :: rj, gk :: rk, h, 0, _ => by
    simp only [subWalkInner, Bool.and_eq_true] at h
    exact le_of_ble h.1
  | gj :: rj, gk :: rk, h, j + 1, hj => by
    simp only [subWalkInner, Bool.and_eq_true] at h
    exact subWalkInner_sound h.2 j (Nat.lt_of_succ_lt_succ hj)

private def subWalkOuter (base : List Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | gi :: ri, gk :: rk => subWalkInner gi base (gk :: rk) && subWalkOuter base ri rk
  | _ :: _, [] => false

private theorem subWalkOuter_sound {{base : List Nat}} : ∀ {{li lk : List Nat}},
    subWalkOuter base li lk = true →
    ∀ i j, i < li.length → j < base.length →
      (lk.drop i).getD j 0 ≤ li.getD i 0 + base.getD j 0
  | [], _, _, _, _, hi, _ => by cases hi
  | _ :: _, [], h, _, _, _, _ => by cases h
  | gi :: ri, gk :: rk, h, 0, j, _, hj => by
    simp only [subWalkOuter, Bool.and_eq_true] at h
    exact subWalkInner_sound h.1 j hj
  | gi :: ri, gk :: rk, h, i + 1, j, hi, hj => by
    simp only [subWalkOuter, Bool.and_eq_true] at h
    exact subWalkOuter_sound h.2 i j (Nat.lt_of_succ_lt_succ hi) hj

private theorem subWalk_ok : subWalkOuter gList gList gList2 = true := by rfl

private theorem prof160_sub_sound :
    ∀ i j, i < prof160_137.P → j < prof160_137.P →
      prof160_137.Gmod (i + j) ≤ prof160_137.Gmod i + prof160_137.Gmod j := by
  intro i j hi hj
  have hi' : i < gList.length := by rw [gList_len]; exact hi
  have hj' : j < gList.length := by rw [gList_len]; exact hj
  have h := subWalkOuter_sound subWalk_ok i j hi' hj'
  rw [list_getD_drop] at h
  rw [gList2_getD (by change i < 324 at hi; change j < 324 at hj; omega)] at h
  have hgi : gList.getD i 0 = prof160_137.Gmod i := by
    unfold Profile.Gmod prof160_137 Profile.P g160_137
    rw [Nat.mod_eq_of_lt (by change i < 324 at hi; omega)]
  have hgj : gList.getD j 0 = prof160_137.Gmod j := by
    unfold Profile.Gmod prof160_137 Profile.P g160_137
    rw [Nat.mod_eq_of_lt (by change j < 324 at hj; omega)]
  rw [hgi, hgj] at h
  exact h

theorem F160_137_sub {{d : Nat}} (hd : 0 < d) (x y : Nat) :
    F160_137 d (x + y) ≤ F160_137 d x + F160_137 d y :=
  prof160_137.sub prof160_sub_sound hd x y

/-! ### 2. O(1) Sliding-List Pure-Kernel Gluing Certification (`P = 324`) -/

private def glueCell (g1 g1' a1 g2 g2' m0 m1 m2 m3 : Nat) : Bool :=
  Nat.ble (g1 + g2) (a1 + m0) &&
  Nat.ble (g1' + g2) (a1 + 179200 + m2) &&
  Nat.ble (g1 + g2') (a1 + m1) &&
  Nat.ble (g1' + g2') (a1 + 179200 + m3) &&
  Nat.ble ((g1 + g1') + 2 * g2) (2 * a1 + 179200 + 2 * m1) &&
  Nat.ble ((g1 + g1') + 2 * g2') (2 * a1 + 179200 + 2 * m2)

private def glueGtInner (g1 g1' a1 : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, g2 :: g2' :: r2, m0 :: m1 :: m2 :: m3 :: rM =>
    glueCell g1 g1' a1 g2 g2' m0 m1 m2 m3 &&
    glueGtInner g1 g1' a1 n (g2' :: r2) (m1 :: m2 :: m3 :: rM)
  | _ + 1, _, _ => false

private theorem glueGtInner_sound {{g1 g1' a1 : Nat}} : ∀ {{n : Nat}} {{l2 lM : List Nat}},
    glueGtInner g1 g1' a1 n l2 lM = true →
    ∀ j, j < n →
      glueCell g1 g1' a1 (l2.getD j 0) (l2.getD (j + 1) 0)
        (lM.getD j 0) (lM.getD (j + 1) 0) (lM.getD (j + 2) 0) (lM.getD (j + 3) 0) = true
  | 0, _, _, _, _, hj => by cases hj
  | _ + 1, [], _, h, _, _ => by cases h
  | _ + 1, [_], _, h, _, _ => by cases h
  | _ + 1, _ :: _ :: _, [], h, _, _ => by cases h
  | _ + 1, _ :: _ :: _, [_], h, _, _ => by cases h
  | _ + 1, _ :: _ :: _, [_, _], h, _, _ => by cases h
  | _ + 1, _ :: _ :: _, [_, _, _], h, _, _ => by cases h
  | n + 1, g2 :: g2' :: r2, m0 :: m1 :: m2 :: m3 :: rM, h, 0, _ => by
    simp only [glueGtInner, Bool.and_eq_true] at h
    exact h.1
  | n + 1, g2 :: g2' :: r2, m0 :: m1 :: m2 :: m3 :: rM, h, j + 1, hj => by
    simp only [glueGtInner, Bool.and_eq_true] at h
    exact glueGtInner_sound h.2 j (Nat.lt_of_succ_lt_succ hj)

private def glueGtOuter (base2 : List Nat) (tot : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, g1 :: g1' :: r1, m0 :: m1 :: rM =>
    let q1 := tot - (n + 1)
    glueGtInner g1 g1' (179200 * q1) q1 base2 (m0 :: m1 :: rM) &&
    glueGtOuter base2 tot n (g1' :: r1) rM
  | _ + 1, _, _ => false

private theorem glueGtOuter_sound {{base2 : List Nat}} : ∀ {{tot n : Nat}} {{l1 lM : List Nat}},
    n ≤ tot →
    glueGtOuter base2 tot n l1 lM = true →
    ∀ k, k < n → ∀ j, j < (tot - n) + k →
      glueCell (l1.getD k 0) (l1.getD (k + 1) 0) (179200 * ((tot - n) + k))
        (base2.getD j 0) (base2.getD (j + 1) 0)
        ((lM.drop (2 * k)).getD j 0) ((lM.drop (2 * k)).getD (j + 1) 0)
        ((lM.drop (2 * k)).getD (j + 2) 0) ((lM.drop (2 * k)).getD (j + 3) 0) = true
  | _, 0, _, _, _, _, _, hk, _, _ => by cases hk
  | _, _ + 1, [], _, _, h, _, _, _, _ => by cases h
  | _, _ + 1, [_], _, _, h, _, _, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [], _, h, _, _, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_], _, h, _, _, _, _ => by cases h
  | tot, n + 1, g1 :: g1' :: r1, m0 :: m1 :: rM, hle, h, 0, _, j, hj => by
    simp only [glueGtOuter, Bool.and_eq_true] at h
    have hj' : j < tot - (n + 1) := by omega
    have hcell := glueGtInner_sound h.1 j hj'
    simpa [show tot - (n + 1) + 0 = tot - (n + 1) by omega] using hcell
  | tot, n + 1, g1 :: g1' :: r1, m0 :: m1 :: rM, hle, h, k + 1, hk, j, hj => by
    simp only [glueGtOuter, Bool.and_eq_true] at h
    have ih := glueGtOuter_sound (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk) j (by omega)
    have hq : tot - n + k = tot - (n + 1) + (k + 1) := by omega
    rw [hq] at ih
    simpa [show 2 * (k + 1) = (2 * k) + 2 by omega] using ih

private theorem glueGt_ok : glueGtOuter gList2 324 324 gList2 gList4 = true := by rfl

private def glueLeInner (g2 g2' : Nat) (tot : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, g1 :: g1' :: r1, m0 :: m1 :: m2 :: m3 :: rM =>
    let q1 := tot - (n + 1)
    glueCell g1 g1' (179200 * (324 + q1)) g2 g2' m0 m1 m2 m3 &&
    glueLeInner g2 g2' tot n (g1' :: r1) (m2 :: m3 :: rM)
  | _ + 1, _, _ => false

private theorem glueLeInner_sound {{g2 g2' : Nat}} : ∀ {{tot n : Nat}} {{l1 lM : List Nat}},
    n ≤ tot →
    glueLeInner g2 g2' tot n l1 lM = true →
    ∀ k, k < n →
      glueCell (l1.getD k 0) (l1.getD (k + 1) 0) (179200 * (324 + ((tot - n) + k)))
        g2 g2'
        (lM.getD (2 * k) 0) (lM.getD (2 * k + 1) 0)
        (lM.getD (2 * k + 2) 0) (lM.getD (2 * k + 3) 0) = true
  | _, 0, _, _, _, _, _, hk => by cases hk
  | _, _ + 1, [], _, _, h, _, _ => by cases h
  | _, _ + 1, [_], _, _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_, _], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_, _, _], _, h, _, _ => by cases h
  | tot, n + 1, g1 :: g1' :: r1, m0 :: m1 :: m2 :: m3 :: rM, hle, h, 0, _ => by
    simp only [glueLeInner, Bool.and_eq_true] at h
    simpa [show tot - (n + 1) + 0 = tot - (n + 1) by omega] using h.1
  | tot, n + 1, g1 :: g1' :: r1, m0 :: m1 :: m2 :: m3 :: rM, hle, h, k + 1, hk => by
    simp only [glueLeInner, Bool.and_eq_true] at h
    have ih := glueLeInner_sound (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk)
    have hq : tot - n + k = tot - (n + 1) + (k + 1) := by omega
    rw [hq] at ih
    exact ih

private def glueLeOuter (base2 : List Nat) (tot : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, g2 :: g2' :: r2, m0 :: rM =>
    let q2 := tot - (n + 1)
    glueLeInner g2 g2' (q2 + 1) (q2 + 1) base2 (m0 :: rM) &&
    glueLeOuter base2 tot n (g2' :: r2) rM
  | _ + 1, _, _ => false

private theorem glueLeOuter_sound {{base2 : List Nat}} : ∀ {{tot n : Nat}} {{l2 lM : List Nat}},
    n ≤ tot →
    glueLeOuter base2 tot n l2 lM = true →
    ∀ k, k < n → ∀ q1, q1 ≤ (tot - n) + k →
      glueCell (base2.getD q1 0) (base2.getD (q1 + 1) 0) (179200 * (324 + q1))
        (l2.getD k 0) (l2.getD (k + 1) 0)
        ((lM.drop k).getD (2 * q1) 0) ((lM.drop k).getD (2 * q1 + 1) 0)
        ((lM.drop k).getD (2 * q1 + 2) 0) ((lM.drop k).getD (2 * q1 + 3) 0) = true
  | _, 0, _, _, _, _, _, hk, _, _ => by cases hk
  | _, _ + 1, [], _, _, h, _, _, _, _ => by cases h
  | _, _ + 1, [_], _, _, h, _, _, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [], _, h, _, _, _, _ => by cases h
  | tot, n + 1, g2 :: g2' :: r2, m0 :: rM, hle, h, 0, _, q1, hq1 => by
    simp only [glueLeOuter, Bool.and_eq_true] at h
    have hcell := glueLeInner_sound (Nat.le_refl _) h.1 q1 (by omega)
    simpa [Nat.sub_self, Nat.zero_add] using hcell
  | tot, n + 1, g2 :: g2' :: r2, m0 :: rM, hle, h, k + 1, hk, q1, hq1 => by
    simp only [glueLeOuter, Bool.and_eq_true] at h
    exact glueLeOuter_sound (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk) q1 (by omega)

private theorem glueLe_ok : glueLeOuter gList2 324 324 gList2 gList4 = true := by rfl

private def glueDiagWalk (tot : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, g0 :: g1 :: rG, m0 :: m1 :: m2 :: m3 :: rM =>
    let q := tot - (n + 1)
    Nat.ble (g0 + g0) (179200 * q + m0) &&
    Nat.ble ((g0 + g1) + 2 * g0) (179200 * (2 * q + 1) + 2 * m1) &&
    Nat.ble (g1 + g0) (179200 * (q + 1) + m2) &&
    Nat.ble (g1 + g1) (179200 * (q + 1) + m3) &&
    Nat.ble (2 * (2 * g0 + g1)) (179200 * (3 * q + 1) + 3 * m1) &&
    Nat.ble (2 * (g0 + 2 * g1)) (179200 * (3 * q + 2) + 3 * m2) &&
    glueDiagWalk tot n (g1 :: rG) (m3 :: rM)
  | _ + 1, _, _ => false

private theorem glueDiagWalk_sound : ∀ {{tot n : Nat}} {{lG lM : List Nat}},
    n ≤ tot →
    glueDiagWalk tot n lG lM = true →
    ∀ k, k < n →
      let q := (tot - n) + k
      let g0 := lG.getD k 0
      let g1 := lG.getD (k + 1) 0
      let m0 := lM.getD (3 * k) 0
      let m1 := lM.getD (3 * k + 1) 0
      let m2 := lM.getD (3 * k + 2) 0
      let m3 := lM.getD (3 * k + 3) 0
      g0 + g0 ≤ 179200 * q + m0 ∧
      (g0 + g1) + 2 * g0 ≤ 179200 * (2 * q + 1) + 2 * m1 ∧
      g1 + g0 ≤ 179200 * (q + 1) + m2 ∧
      g1 + g1 ≤ 179200 * (q + 1) + m3 ∧
      2 * (2 * g0 + g1) ≤ 179200 * (3 * q + 1) + 3 * m1 ∧
      2 * (g0 + 2 * g1) ≤ 179200 * (3 * q + 2) + 3 * m2
  | _, 0, _, _, _, _, _, hk => by cases hk
  | _, _ + 1, [], _, _, h, _, _ => by cases h
  | _, _ + 1, [_], _, _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_, _], _, h, _, _ => by cases h
  | _, _ + 1, _ :: _ :: _, [_, _, _], _, h, _, _ => by cases h
  | tot, n + 1, g0 :: g1 :: rG, m0 :: m1 :: m2 :: m3 :: rM, hle, h, 0, _ => by
    simp only [glueDiagWalk, Bool.and_eq_true] at h
    dsimp only
    rw [show tot - (n + 1) + 0 = tot - (n + 1) by omega]
    exact ⟨le_of_ble h.1.1.1.1.1.1, le_of_ble h.1.1.1.1.1.2, le_of_ble h.1.1.1.1.2,
           le_of_ble h.1.1.1.2, le_of_ble h.1.1.2, le_of_ble h.1.2⟩
  | tot, n + 1, g0 :: g1 :: rG, m0 :: m1 :: m2 :: m3 :: rM, hle, h, k + 1, hk => by
    simp only [glueDiagWalk, Bool.and_eq_true] at h
    have ih := glueDiagWalk_sound (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk)
    dsimp only at ih ⊢
    rw [show tot - (n + 1) + (k + 1) = tot - n + k by omega]
    exact ih

private theorem glueDiag_ok : glueDiagWalk 324 324 gList2 gList4 = true := by rfl

private theorem glueCell_unpack {{g1 g1' a1 g2 g2' m0 m1 m2 m3 : Nat}}
    (h : glueCell g1 g1' a1 g2 g2' m0 m1 m2 m3 = true) :
    (g1 + g2 ≤ a1 + m0 ∧
     g1' + g2 ≤ a1 + 179200 + m2 ∧
     g1 + g2' ≤ a1 + m1 ∧
     g1' + g2' ≤ a1 + 179200 + m3) ∧
    ((g1 + g1') + 2 * g2 ≤ 2 * a1 + 179200 + 2 * m1 ∧
     (g1 + g1') + 2 * g2' ≤ 2 * a1 + 179200 + 2 * m2) := by
  simp only [glueCell, Bool.and_eq_true] at h
  exact ⟨⟨le_of_ble h.1.1.1.1.1, le_of_ble h.1.1.1.1.2, le_of_ble h.1.1.1.2, le_of_ble h.1.1.2⟩,
         ⟨le_of_ble h.1.2, le_of_ble h.2⟩⟩

private theorem prof160_glue_cert : Profile.GlueCert prof160_137 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q1 q2 hlt hq1
    have hq1' : q1 < 324 := hq1
    have hc := glueGtOuter_sound (Nat.le_refl 324) glueGt_ok q1 hq1' q2 (by omega)
    rw [Nat.sub_self, Nat.zero_add] at hc
    simp only [list_getD_drop] at hc
    rw [gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega),
        gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega)] at hc
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := glueCell_unpack hc
    rw [show 2 * q1 + (q2 + 1) = 2 * q1 + q2 + 1 by omega] at h3
    rw [show 2 * q1 + (q2 + 2) = 2 * (q1 + 1) + q2 by omega] at h2
    rw [show 2 * q1 + (q2 + 3) = 2 * (q1 + 1) + q2 + 1 by omega] at h4
    change _ ≤ 179200 * q1 + _ ∧ _ ≤ 179200 * (q1 + 1) + _ ∧
           _ ≤ 179200 * q1 + _ ∧ _ ≤ 179200 * (q1 + 1) + _
    omega
  · intro q1 q2 hlt hq1
    have hq1' : q1 < 324 := hq1
    have hc := glueGtOuter_sound (Nat.le_refl 324) glueGt_ok q1 hq1' q2 (by omega)
    rw [Nat.sub_self, Nat.zero_add] at hc
    simp only [list_getD_drop] at hc
    rw [gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega),
        gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega)] at hc
    obtain ⟨_, ⟨h5, h6⟩⟩ := glueCell_unpack hc
    rw [show 2 * q1 + (q2 + 1) = 2 * q1 + q2 + 1 by omega] at h5
    rw [show 2 * q1 + (q2 + 2) = 2 * q1 + q2 + 2 by omega] at h6
    change _ ≤ 179200 * (2 * q1 + 1) + _ ∧ _ ≤ 179200 * (2 * q1 + 1) + _
    omega
  · intro q1 q2 hle hq2
    have hq2' : q2 < 324 := hq2
    have hc := glueLeOuter_sound (Nat.le_refl 324) glueLe_ok q2 hq2' q1 (by omega)
    simp only [list_getD_drop] at hc
    rw [gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega),
        gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega)] at hc
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := glueCell_unpack hc
    rw [show q2 + 2 * q1 = 2 * q1 + q2 by omega] at h1
    rw [show q2 + (2 * q1 + 2) = 2 * (q1 + 1) + q2 by omega] at h2
    rw [show q2 + (2 * q1 + 1) = 2 * q1 + q2 + 1 by omega] at h3
    rw [show q2 + (2 * q1 + 3) = 2 * (q1 + 1) + q2 + 1 by omega] at h4
    change _ ≤ 179200 * (324 + q1) + _ ∧ _ ≤ 179200 * (324 + q1 + 1) + _ ∧
           _ ≤ 179200 * (324 + q1) + _ ∧ _ ≤ 179200 * (324 + q1 + 1) + _
    omega
  · intro q1 q2 hle hq2
    have hq2' : q2 < 324 := hq2
    have hc := glueLeOuter_sound (Nat.le_refl 324) glueLe_ok q2 hq2' q1 (by omega)
    simp only [list_getD_drop] at hc
    rw [gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega), gList2_getD (by omega),
        gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega)] at hc
    obtain ⟨_, ⟨h5, h6⟩⟩ := glueCell_unpack hc
    rw [show q2 + (2 * q1 + 1) = 2 * q1 + q2 + 1 by omega] at h5
    rw [show q2 + (2 * q1 + 2) = 2 * q1 + q2 + 2 by omega] at h6
    change _ ≤ 179200 * (2 * (324 + q1) + 1) + _ ∧ _ ≤ 179200 * (2 * (324 + q1) + 1) + _
    omega
  · intro q hq
    have hq' : q < 324 := hq
    have hc := glueDiagWalk_sound (Nat.le_refl 324) glueDiag_ok q hq'
    dsimp only at hc
    rw [Nat.sub_self, Nat.zero_add] at hc
    rw [gList2_getD (by omega), gList2_getD (by omega),
        gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega), gList4_getD (by omega)] at hc
    exact hc

theorem F160_137_glue {{d : Nat}} (hd : 0 < d) {{x y : Nat}} (hyx : y ≤ x) :
    F160_137 d x + F160_137 d y ≤ F160_137 d (2 * x + y) :=
  prof160_137.glue prof160_glue_cert hd hyx

/-! ### 3. O(1) Sliding-List Pure-Kernel 1D Lift Engine (`q ≤ 323`) -/

def liftWalkInner (b q cA qi g0 g1 : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | m + 1, mj :: rM =>
    let j := q - m
    Nat.ble (b * ((q - j) * g0 + j * g1)) (cA * (qi + j) + q * mj) &&
    liftWalkInner b q cA qi g0 g1 m rM
  | _ + 1, [] => false

private theorem liftWalkInner_sound {{b q cA qi g0 g1 : Nat}} : ∀ {{m : Nat}} {{lM : List Nat}},
    m ≤ q + 1 →
    liftWalkInner b q cA qi g0 g1 m lM = true →
    ∀ k, k < m →
      let j := (q + 1 - m) + k
      b * ((q - j) * g0 + j * g1) ≤ cA * (qi + j) + q * lM.getD k 0
  | 0, _, _, _, _, hk => by cases hk
  | _ + 1, [], _, h, _, _ => by cases h
  | m + 1, mj :: rM, hle, h, 0, _ => by
    simp only [liftWalkInner, Bool.and_eq_true] at h
    dsimp only
    rw [show q + 1 - (m + 1) + 0 = q - m by omega]
    exact le_of_ble h.1
  | m + 1, mj :: rM, hle, h, k + 1, hk => by
    simp only [liftWalkInner, Bool.and_eq_true] at h
    have ih := liftWalkInner_sound (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk)
    dsimp only at ih ⊢
    rw [show q + 1 - (m + 1) + (k + 1) = q + 1 - m + k by omega]
    exact ih

def liftWalkOuter (b q : Nat) (tot : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n + 1, g0 :: g1 :: rI =>
    let i := tot - (n + 1)
    let qi := q * i
    liftWalkInner b q (179200 * (q - b)) qi g0 g1 (q + 1) (gList2.drop (qi % 324)) &&
    liftWalkOuter b q tot n (g1 :: rI)
  | _ + 1, _ => false

private theorem liftWalkOuter_sound {{b q : Nat}} (hq : q < 324) : ∀ {{tot n : Nat}} {{lI : List Nat}},
    n ≤ tot →
    liftWalkOuter b q tot n lI = true →
    ∀ k, k < n → ∀ j, j ≤ q →
      let i := (tot - n) + k
      b * ((q - j) * lI.getD k 0 + j * lI.getD (k + 1) 0) ≤
        179200 * (q - b) * (q * i + j) + q * prof160_137.Gmod (q * i + j)
  | _, 0, _, _, _, _, hk, _, _ => by cases hk
  | _, _ + 1, [], _, h, _, _, _, _ => by cases h
  | _, _ + 1, [_], _, h, _, _, _, _ => by cases h
  | tot, n + 1, g0 :: g1 :: rI, hle, h, 0, _, j, hj => by
    simp only [liftWalkOuter, Bool.and_eq_true] at h
    have hc := liftWalkInner_sound (Nat.le_refl (q + 1)) h.1 j (by omega)
    dsimp only at hc ⊢
    rw [Nat.sub_self, Nat.zero_add, list_getD_drop] at hc
    have hmod : (q * (tot - (n + 1))) % 324 + j < 648 := by
      have := Nat.mod_lt (q * (tot - (n + 1))) (by decide : 0 < 324)
      omega
    rw [gList2_getD hmod] at hc
    have hgm : prof160_137.Gmod ((q * (tot - (n + 1))) % 324 + j) =
               prof160_137.Gmod (q * (tot - (n + 1) + 0) + j) := by
      change g160_137 (((q * (tot - (n + 1))) % 324 + j) % 324) =
             g160_137 ((q * (tot - (n + 1) + 0) + j) % 324)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [Nat.add_zero]
    rw [hgm] at hc
    simpa [Nat.add_zero] using hc
  | tot, n + 1, g0 :: g1 :: rI, hle, h, k + 1, hk, j, hj => by
    simp only [liftWalkOuter, Bool.and_eq_true] at h
    have ih := liftWalkOuter_sound hq (by omega) h.2 k (Nat.lt_of_succ_lt_succ hk) j hj
    dsimp only at ih ⊢
    rw [show tot - (n + 1) + (k + 1) = tot - n + k by omega]
    exact ih

theorem liftWalk_sound {{b q : Nat}} (hq : q < 324)
    (h : liftWalkOuter b q 324 324 gList2 = true) :
    ∀ i j, i < prof160_137.P → j ≤ q →
      b * ((q - j) * prof160_137.Gmod i + j * prof160_137.Gmod (i + 1)) ≤
        prof160_137.A * (q - b) * (q * i + j) + q * prof160_137.Gmod (q * i + j) := by
  intro i j hi hj
  have hi' : i < 324 := hi
  have hc := liftWalkOuter_sound hq (Nat.le_refl 324) h i hi' j hj
  dsimp only at hc
  rw [Nat.sub_self, Nat.zero_add, gList2_getD (by omega), gList2_getD (by omega)] at hc
  exact hc

private theorem lift_2_3_ok : liftWalkOuter 2 3 324 324 gList2 = true := by rfl

theorem F160_137_lift_stanley_2_3 {{d x : Nat}} (hd : 0 < d) : 2 * F160_137 d x ≤ F160_137 d (3 * x) :=
  prof160_137.exact_lift_1d 2 3 (by decide) (by decide) (liftWalk_sound (by decide) lift_2_3_ok) hd x

/-- **Global Asymmetric Mod-3 Lift (`∀ d > 0, x, y`, NO `y ≤ x` restriction!):** -/
theorem F160_137_asym_mod3 {{d : Nat}} (hd : 0 < d) (x y : Nat) :
    2 * F160_137 d x + F160_137 d y ≤ F160_137 d (6 * x + 3 * y) := by
  have h23 : 2 * F160_137 d x ≤ F160_137 d (3 * x) := F160_137_lift_stanley_2_3 hd
  by_cases h : y ≤ 3 * x
  · have hg := F160_137_glue hd h
    have hm := F160_137_mono hd (show 2 * (3 * x) + y ≤ 6 * x + 3 * y by omega)
    omega
  · have hg := F160_137_glue hd (show 3 * x ≤ y by omega)
    have hm := F160_137_mono hd (show 2 * y + 3 * x ≤ 6 * x + 3 * y by omega)
    omega

end ZeroGapDoubling160
"""
(LIB / "Profile160.lean").write_text(profile_lean, encoding="utf-8")

# 6. Write Profile160Lifts.lean using blazing-fast `liftWalkOuter`!
all_1d_lifts = [(b, q, f"stanley_{b}_{q}") for b, q in pareto if (b, q) != (2, 3)]
for b, q in extra_cyclic_pareto:
    if not any(b0 == b and q0 == q for b0, q0, _ in all_1d_lifts) and (b, q) != (2, 3):
        all_1d_lifts.append((b, q, f"cyclic_{b}_{q}"))

ll = [
    "import ZeroGapDoubling160.Profile160",
    "",
    "namespace ZeroGapDoubling160",
    "set_option maxRecDepth 200000",
    "set_option maxHeartbeats 2000000",
    ""
]
for b, q, tag in all_1d_lifts:
    ll.append(f"private theorem lift_{tag}_ok : liftWalkOuter {b} {q} 324 324 gList2 = true := by rfl")
    ll.append(f"theorem F160_137_lift_{tag} {{d x : Nat}} (hd : 0 < d) : {b} * F160_137 d x ≤ F160_137 d ({q} * x) :=")
    ll.append(f"  prof160_137.exact_lift_1d {b} {q} (by decide) (by decide) (liftWalk_sound (by decide) lift_{tag}_ok) hd x\n")

ll.append("end ZeroGapDoubling160")
(LIB / "Profile160Lifts.lean").write_text("\n".join(ll), encoding="utf-8")
print(f"Wrote O(1) sliding-list Profile160.lean & Profile160Lifts.lean ({len(all_1d_lifts)} lifts)!")
