import Observable.Access
namespace Observable
noncomputable section
theorem perspective_diff (x y z t : ℝ) (hz : z≠0) (ht : t≠0) :
    (y/t-x/z)*t=(y-x)-(x/z)*(t-z) := by field_simp; ring

theorem projection_cauchy (du dv dz u v : ℝ) :
    (du-u*dz)^2+(dv-v*dz)^2 ≤ (1+u^2+v^2)*(du^2+dv^2+dz^2) := by
  nlinarith [sq_nonneg (dz+u*du+v*dv),sq_nonneg (u*dv-v*du)]

theorem lower_depth {t z f e k : ℝ} (hz : 0<z) (h : z≤t) (hn : 0≤f)
    (u : f*t^2≤k*e) : f≤k*e/z^2 := by
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by nlinarith : z^2≤t^2) hn).trans u

theorem pose_bound (R M C : ℝ) :
    (R*M+C)^2≤(1+M^2)*(R^2+C^2) := by nlinarith [sq_nonneg (R-M*C)]

theorem profile_modulus {X Y : Type*} {a b : ℝ} (v : X → ℝ) (w : Y → ℝ)
    (hv : lower v a) (hw : lower w b) (d : ℝ)
    (h : ∀ y,∃ x,v x≤w y+d) : a≤b+d := by
  apply sub_le_iff_le_add.mp
  apply hw.2
  intro y
  obtain ⟨x,t⟩ := h y
  exact sub_le_iff_le_add.mpr ((hv.1 x).trans t)

end
end Observable
