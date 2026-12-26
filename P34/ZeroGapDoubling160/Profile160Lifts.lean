import ZeroGapDoubling160.Profile160

namespace ZeroGapDoubling160
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem lift_stanley_3_7_ok : liftWalkOuter 3 7 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_3_7 {d x : Nat} (hd : 0 < d) : 3 * F160_137 d x ≤ F160_137 d (7 * x) :=
  prof160_137.exact_lift_1d 3 7 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_3_7_ok) hd x

private theorem lift_stanley_4_9_ok : liftWalkOuter 4 9 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_4_9 {d x : Nat} (hd : 0 < d) : 4 * F160_137 d x ≤ F160_137 d (9 * x) :=
  prof160_137.exact_lift_1d 4 9 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_4_9_ok) hd x

private theorem lift_stanley_5_17_ok : liftWalkOuter 5 17 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_5_17 {d x : Nat} (hd : 0 < d) : 5 * F160_137 d x ≤ F160_137 d (17 * x) :=
  prof160_137.exact_lift_1d 5 17 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_5_17_ok) hd x

private theorem lift_stanley_6_21_ok : liftWalkOuter 6 21 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_6_21 {d x : Nat} (hd : 0 < d) : 6 * F160_137 d x ≤ F160_137 d (21 * x) :=
  prof160_137.exact_lift_1d 6 21 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_6_21_ok) hd x

private theorem lift_stanley_7_25_ok : liftWalkOuter 7 25 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_7_25 {d x : Nat} (hd : 0 < d) : 7 * F160_137 d x ≤ F160_137 d (25 * x) :=
  prof160_137.exact_lift_1d 7 25 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_7_25_ok) hd x

private theorem lift_stanley_8_27_ok : liftWalkOuter 8 27 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_8_27 {d x : Nat} (hd : 0 < d) : 8 * F160_137 d x ≤ F160_137 d (27 * x) :=
  prof160_137.exact_lift_1d 8 27 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_8_27_ok) hd x

private theorem lift_stanley_9_39_ok : liftWalkOuter 9 39 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_9_39 {d x : Nat} (hd : 0 < d) : 9 * F160_137 d x ≤ F160_137 d (39 * x) :=
  prof160_137.exact_lift_1d 9 39 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_9_39_ok) hd x

private theorem lift_stanley_10_43_ok : liftWalkOuter 10 43 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_10_43 {d x : Nat} (hd : 0 < d) : 10 * F160_137 d x ≤ F160_137 d (43 * x) :=
  prof160_137.exact_lift_1d 10 43 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_10_43_ok) hd x

private theorem lift_stanley_11_45_ok : liftWalkOuter 11 45 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_11_45 {d x : Nat} (hd : 0 < d) : 11 * F160_137 d x ≤ F160_137 d (45 * x) :=
  prof160_137.exact_lift_1d 11 45 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_11_45_ok) hd x

private theorem lift_stanley_12_49_ok : liftWalkOuter 12 49 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_12_49 {d x : Nat} (hd : 0 < d) : 12 * F160_137 d x ≤ F160_137 d (49 * x) :=
  prof160_137.exact_lift_1d 12 49 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_12_49_ok) hd x

private theorem lift_stanley_13_55_ok : liftWalkOuter 13 55 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_13_55 {d x : Nat} (hd : 0 < d) : 13 * F160_137 d x ≤ F160_137 d (55 * x) :=
  prof160_137.exact_lift_1d 13 55 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_13_55_ok) hd x

private theorem lift_stanley_14_59_ok : liftWalkOuter 14 59 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_14_59 {d x : Nat} (hd : 0 < d) : 14 * F160_137 d x ≤ F160_137 d (59 * x) :=
  prof160_137.exact_lift_1d 14 59 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_14_59_ok) hd x

private theorem lift_stanley_15_63_ok : liftWalkOuter 15 63 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_15_63 {d x : Nat} (hd : 0 < d) : 15 * F160_137 d x ≤ F160_137 d (63 * x) :=
  prof160_137.exact_lift_1d 15 63 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_15_63_ok) hd x

private theorem lift_stanley_16_67_ok : liftWalkOuter 16 67 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_16_67 {d x : Nat} (hd : 0 < d) : 16 * F160_137 d x ≤ F160_137 d (67 * x) :=
  prof160_137.exact_lift_1d 16 67 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_16_67_ok) hd x

private theorem lift_stanley_19_85_ok : liftWalkOuter 19 85 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_19_85 {d x : Nat} (hd : 0 < d) : 19 * F160_137 d x ≤ F160_137 d (85 * x) :=
  prof160_137.exact_lift_1d 19 85 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_19_85_ok) hd x

private theorem lift_stanley_20_87_ok : liftWalkOuter 20 87 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_20_87 {d x : Nat} (hd : 0 < d) : 20 * F160_137 d x ≤ F160_137 d (87 * x) :=
  prof160_137.exact_lift_1d 20 87 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_20_87_ok) hd x

private theorem lift_stanley_21_93_ok : liftWalkOuter 21 93 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_21_93 {d x : Nat} (hd : 0 < d) : 21 * F160_137 d x ≤ F160_137 d (93 * x) :=
  prof160_137.exact_lift_1d 21 93 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_21_93_ok) hd x

private theorem lift_stanley_22_97_ok : liftWalkOuter 22 97 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_22_97 {d x : Nat} (hd : 0 < d) : 22 * F160_137 d x ≤ F160_137 d (97 * x) :=
  prof160_137.exact_lift_1d 22 97 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_22_97_ok) hd x

private theorem lift_stanley_23_101_ok : liftWalkOuter 23 101 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_23_101 {d x : Nat} (hd : 0 < d) : 23 * F160_137 d x ≤ F160_137 d (101 * x) :=
  prof160_137.exact_lift_1d 23 101 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_23_101_ok) hd x

private theorem lift_stanley_24_105_ok : liftWalkOuter 24 105 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_24_105 {d x : Nat} (hd : 0 < d) : 24 * F160_137 d x ≤ F160_137 d (105 * x) :=
  prof160_137.exact_lift_1d 24 105 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_24_105_ok) hd x

private theorem lift_stanley_31_139_ok : liftWalkOuter 31 139 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_31_139 {d x : Nat} (hd : 0 < d) : 31 * F160_137 d x ≤ F160_137 d (139 * x) :=
  prof160_137.exact_lift_1d 31 139 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_31_139_ok) hd x

private theorem lift_stanley_32_143_ok : liftWalkOuter 32 143 324 324 gList2 = true := by rfl
theorem F160_137_lift_stanley_32_143 {d x : Nat} (hd : 0 < d) : 32 * F160_137 d x ≤ F160_137 d (143 * x) :=
  prof160_137.exact_lift_1d 32 143 (by decide) (by decide) (liftWalk_sound (by decide) lift_stanley_32_143_ok) hd x

private theorem lift_cyclic_1_2_ok : liftWalkOuter 1 2 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_1_2 {d x : Nat} (hd : 0 < d) : 1 * F160_137 d x ≤ F160_137 d (2 * x) :=
  prof160_137.exact_lift_1d 1 2 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_1_2_ok) hd x

private theorem lift_cyclic_5_15_ok : liftWalkOuter 5 15 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_5_15 {d x : Nat} (hd : 0 < d) : 5 * F160_137 d x ≤ F160_137 d (15 * x) :=
  prof160_137.exact_lift_1d 5 15 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_5_15_ok) hd x

private theorem lift_cyclic_6_17_ok : liftWalkOuter 6 17 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_6_17 {d x : Nat} (hd : 0 < d) : 6 * F160_137 d x ≤ F160_137 d (17 * x) :=
  prof160_137.exact_lift_1d 6 17 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_6_17_ok) hd x

private theorem lift_cyclic_7_22_ok : liftWalkOuter 7 22 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_7_22 {d x : Nat} (hd : 0 < d) : 7 * F160_137 d x ≤ F160_137 d (22 * x) :=
  prof160_137.exact_lift_1d 7 22 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_7_22_ok) hd x

private theorem lift_cyclic_8_26_ok : liftWalkOuter 8 26 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_8_26 {d x : Nat} (hd : 0 < d) : 8 * F160_137 d x ≤ F160_137 d (26 * x) :=
  prof160_137.exact_lift_1d 8 26 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_8_26_ok) hd x

private theorem lift_cyclic_10_37_ok : liftWalkOuter 10 37 324 324 gList2 = true := by rfl
theorem F160_137_lift_cyclic_10_37 {d x : Nat} (hd : 0 < d) : 10 * F160_137 d x ≤ F160_137 d (37 * x) :=
  prof160_137.exact_lift_1d 10 37 (by decide) (by decide) (liftWalk_sound (by decide) lift_cyclic_10_37_ok) hd x

end ZeroGapDoubling160