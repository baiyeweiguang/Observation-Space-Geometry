import ObsGeom.Shape
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exact example, distances in integer units. At the specified plane, use
eleven free log-depth velocities plus one horizontal observation velocity.
This file verifies the coefficient-level injectivity of the resulting minor.
The differential is explicitly defined below, with columns ordered as in verify.py. -/
noncomputable section
namespace ObsGeom
open Matrix

def dShape (a b w da db dw : V3) : Fin 6 → ℝ :=
  ![2 * (a ⬝ᵥ da), da ⬝ᵥ b + a ⬝ᵥ db, 2 * (b ⬝ᵥ db),
    da ⬝ᵥ w + a ⬝ᵥ dw, db ⬝ᵥ w + b ⬝ᵥ dw,
    ((da ⨯₃ b) + (a ⨯₃ db)) ⬝ᵥ w + (a ⨯₃ b) ⬝ᵥ dw]

def planeResponse (c : V3) (s t u v h : ℝ) : Fin 6 → ℝ :=
  let p : V3 := ![1,0,4] - c
  let q : V3 := ![0,1,5] - c
  let r : V3 := ![-1,-1,6] - c
  let w : V3 := ![2,2,3] - c
  let dp := s • p + ![p 2*h,0,0]
  dShape (q-p) (r-p) (w-p) (t • q-dp) (u • r-dp) (v • w-dp)

set_option maxHeartbeats 4000000 in
theorem plane_minor_injective (d : Fin 12 → ℝ)
    (hab : planeResponse ![0,0,0] 0 (d 0) (d 1) (d 2) (d 11) =
           planeResponse ![1,0,0] (d 3) (d 4) (d 5) (d 6) 0)
    (hac : planeResponse ![0,0,0] 0 (d 0) (d 1) (d 2) (d 11) =
           planeResponse ![0,1,0] (d 7) (d 8) (d 9) (d 10) 0) :
    d = 0 := by
  have h0 : (12) * d 0 + (8) * d 3 + (-14) * d 4 + (8) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 0)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h1 : (9) * d 0 + (6) * d 1 + (12) * d 3 + (-11) * d 4 + (-7) * d 5 + (12) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 1)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h2 : (30) * d 1 + (16) * d 3 + (-34) * d 5 + (16) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 2)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h3 : (-3) * d 0 + (3) * d 2 + (4) * d 4 + (-4) * d 6 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 3)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h4 : (-9) * d 1 + (4) * d 3 + (10) * d 5 + (-2) * d 6 + (4) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 4)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h5 : (-15) * d 0 + (15) * d 1 + (15) * d 2 + (12) * d 3 + (12) * d 4 + (-12) * d 5 + (-12) * d 6 + (-12) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hab 5)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h6 : (12) * d 0 + (4) * d 7 + (-10) * d 8 + (8) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 0)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h7 : (9) * d 0 + (6) * d 1 + (9) * d 7 + (-10) * d 8 + (-5) * d 9 + (12) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 1)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h8 : (30) * d 1 + (14) * d 7 + (-32) * d 9 + (16) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 2)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h9 : (-3) * d 0 + (3) * d 2 + (-3) * d 7 + (5) * d 8 + (-2) * d 10 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 3)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h10 : (-9) * d 1 + (2) * d 7 + (11) * d 9 + (-1) * d 10 + (4) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 4)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  have h11 : (-15) * d 0 + (15) * d 1 + (15) * d 2 + (15) * d 7 + (15) * d 8 + (-15) * d 9 + (-15) * d 10 + (-12) * d 11 = 0 := by
    have a := sub_eq_zero.mpr (congrFun hac 5)
    simp [planeResponse, dShape, cross_apply] at a
    linear_combination a
  funext j
  change d j = 0
  fin_cases j
  · have step : 2232 * d 0 = 0 := by
      linear_combination (673) * h0 + (-890) * h1 + (195) * h2 + (-452) * h3 + (184) * h4 + (120) * h5 + (863) * h6 + (-910) * h7 + (303) * h8 + (-13) * h9 + (431) * h10 + (-27) * h11
    change d 0 = 0
    linarith only [step]
  · have step : 2232 * d 1 = 0 := by
      linear_combination (3173) * h0 + (-4258) * h1 + (1167) * h2 + (-1156) * h3 + (1208) * h4 + (184) * h5 + (-545) * h6 + (754) * h7 + (-81) * h8 + (691) * h9 + (-17) * h10 + (-91) * h11
    change d 1 = 0
    linarith only [step]
  · have step : 2232 * d 2 = 0 := by
      linear_combination (-2143) * h0 + (2918) * h1 + (-957) * h2 + (116) * h3 + (-1048) * h4 + (136) * h5 + (511) * h6 + (-494) * h7 + (207) * h8 + (163) * h9 + (319) * h10 + (-43) * h11
    change d 2 = 0
    linarith only [step]
  · have step : 6696 * d 3 = 0 := by
      linear_combination (-463) * h0 + (494) * h1 + (-33) * h2 + (-988) * h3 + (524) * h4 + (242) * h5 + (814) * h6 + (-962) * h7 + (222) * h8 + (-407) * h9 + (259) * h10 + (37) * h11
    change d 3 = 0
    linarith only [step]
  · have step : 6696 * d 4 = 0 := by
      linear_combination (611) * h0 + (-1510) * h1 + (381) * h2 + (-1444) * h3 + (680) * h4 + (368) * h5 + (2413) * h6 + (-2522) * h7 + (861) * h8 + (49) * h9 + (1237) * h10 + (-89) * h11
    change d 4 = 0
    linarith only [step]
  · have step : 6696 * d 5 = 0 := by
      linear_combination (7871) * h0 + (-10630) * h1 + (2793) * h2 + (-3292) * h3 + (3368) * h4 + (536) * h5 + (-1283) * h6 + (1846) * h7 + (-147) * h8 + (1897) * h9 + (61) * h10 + (-257) * h11
    change d 5 = 0
    linarith only [step]
  · have step : 6696 * d 6 = 0 := by
      linear_combination (-5725) * h0 + (7058) * h1 + (-2211) * h2 + (-1840) * h3 + (-2092) * h4 + (404) * h5 + (1621) * h6 + (-1586) * h7 + (645) * h8 + (445) * h9 + (985) * h10 + (-125) * h11
    change d 6 = 0
    linarith only [step]
  · have step : 6696 * d 7 = 0 := by
      linear_combination (-1937) * h0 + (2650) * h1 + (-915) * h2 + (-92) * h3 + (-1016) * h4 + (200) * h5 + (1397) * h6 + (-1930) * h7 + (753) * h8 + (-1303) * h9 + (1421) * h10 + (79) * h11
    change d 7 = 0
    linarith only [step]
  · have step : 33480 * d 8 = 0 := by
      linear_combination (5603) * h0 + (-7246) * h1 + (969) * h2 + (-6340) * h3 + (632) * h4 + (2008) * h5 + (13081) * h6 + (-17666) * h7 + (6645) * h8 + (-635) * h9 + (10465) * h10 + (-613) * h11
    change d 8 = 0
    linarith only [step]
  · have step : 6696 * d 9 = 0 := by
      linear_combination (7747) * h0 + (-10382) * h1 + (2793) * h2 + (-3044) * h3 + (2872) * h4 + (536) * h5 + (-1159) * h6 + (1598) * h7 + (-147) * h8 + (1649) * h9 + (557) * h10 + (-257) * h11
    change d 9 = 0
    linarith only [step]
  · have step : 6696 * d 10 = 0 := by
      linear_combination (-6965) * h0 + (9538) * h1 + (-3327) * h2 + (-476) * h3 + (-3704) * h4 + (776) * h5 + (2861) * h6 + (-4066) * h7 + (1761) * h8 + (-919) * h9 + (2597) * h10 + (-497) * h11
    change d 10 = 0
    linarith only [step]
  · have step : 8928 * d 11 = 0 := by
      linear_combination (-879) * h0 + (1158) * h1 + (-237) * h2 + (660) * h3 + (-216) * h4 + (-184) * h5 + (-633) * h6 + (858) * h7 + (-105) * h8 + (735) * h9 + (-45) * h10 + (-95) * h11
    change d 11 = 0
    linarith only [step]
end ObsGeom
