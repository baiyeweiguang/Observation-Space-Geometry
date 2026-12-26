import OSGFull.AxialPixelBase
open Set Matrix ObsGeom
noncomputable section
namespace OSG.Axial
variable {p : ℕ}

theorem image_some (s : Fin p → ℝ) (t r u v : ℝ) (hr : 0 < r) (j : Fin p) :
    image s t (world r u v) (some j) = ![u-s j*r,v] := by
  funext k
  fin_cases k <;> simp [image,world,center] <;> field_simp

theorem image_none (s : Fin p → ℝ) (t r u v : ℝ) (hr : 0 < r) :
    image s t (world r u v) none = ![u/(1-t*r),v/(1-t*r)] := by
  have hd : 1/r-t = (1-t*r)/r := by field_simp
  funext k
  fin_cases k <;> simp [image,world,center] <;> rw [← one_div r,hd,div_div_div_cancel_right₀ hr.ne']

theorem obs_continuous (s : Fin p → ℝ) (a : ℝ) : Continuous (obs s a) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  cases j <;> fin_cases k <;> simp [obs] <;> fun_prop

theorem noiseless (s : Fin p → ℝ) (a l : ℝ) (ha : 1 < a) (hb : a < 2) :
    visible s (1/8) (reference a l) ∧ image s (1/8) (reference a l) = obs s a l := by
  have ha0 : 0 < a := by linarith
  have hd : (1/8:ℝ) < 1/a := (lt_div_iff₀ ha0).mpr (by linarith)
  unfold reference
  constructor
  · intro j
    cases j with
    | none => rw [depth_none]; exact sub_pos.mpr hd
    | some j => rw [depth_some]; positivity
  funext j
  cases j with
  | none => rw [image_none _ _ _ _ _ ha0];simp [obs]
  | some j => rw [image_some _ _ _ _ _ ha0];simp [obs]

theorem coordinates (s : Fin p → ℝ) (hp : 2 ≤ p) (t : ℝ) (X : V3)
    (h : visible s t X) :
    ∃ r u v : ℝ, 0 < r ∧ 0 < 1-t*r ∧ X = world r u v := by
  have hz : 0 < X 2 := by simpa [depth,center] using h (some ⟨0,by omega⟩)
  have hd : 0 < X 2 - t := h none
  refine ⟨1/X 2,X 0/X 2,X 1/X 2,by positivity,?_,?_⟩
  · field_simp
    linarith
  · funext i
    fin_cases i <;> simp [world] <;> field_simp

theorem pinhole (s : Fin p → ℝ) (t : ℝ) (X : V3) (j : Option (Fin p)) :
    let q := (1 : M3)ᵀ *ᵥ (X-center s t j)
    Proper (1 : M3) ∧ q 2 = depth s t X j ∧
      image s t X j = ![q 0 / q 2,q 1 / q 2] := by
  simp [Proper,depth,image]

end OSG.Axial
