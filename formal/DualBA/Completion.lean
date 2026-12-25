import DualBA.Slack
namespace DualBA
noncomputable section

theorem secant_component {a b r v : ℝ} (hr : r ≠ 0) :
    b+((r+v)/r^2*a-b/r)*r-(a/r)*v = a := by
  field_simp
  ring

theorem update_quadratic {s y h x r : ℝ} (hr : r ≠ 0) :
    h + ((r+y)/r^2)*s^2 - 2*s*x/r =
      (h-2*(s/r)*x+(s/r)^2*y) + s^2/r := by
  field_simp
  ring

theorem completed_form {a c d u v x y z : ℝ} (h : a ≠ 0) :
    a*x^2+2*c*x*y+2*d*x*z+u*y^2+v*z^2+2*(c*d/a)*y*z =
      a*(x+(c*y+d*z)/a)^2 + (u-c^2/a)*y^2 + (v-d^2/a)*z^2 := by
  field_simp
  ring

theorem completion_positive {a c d u v x y z : ℝ} (h : 0 < a)
    (hu : 0 < u-c^2/a) (hv : 0 < v-d^2/a) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a*x^2+2*c*x*y+2*d*x*z+u*y^2+v*z^2+2*(c*d/a)*y*z := by
  rw [completed_form h.ne']
  by_cases hy : y = 0
  · by_cases hz : z = 0
    · have hx : x ≠ 0 := hn.resolve_right (fun e => e.elim (fun f => f hy) (fun f => f hz))
      simp only [hy,hz,mul_zero,zero_div,add_zero]
      positivity
    · positivity
  · positivity

theorem determinant_max {u v y : ℝ} : u*v-y^2 ≤ u*v := sub_le_self _ (sq_nonneg _)

theorem conditional_action {d c v a y z : ℝ} :
    v*z+d*((c*y+d*z)-d*z)/a = v*z + d*c/a*y := by ring

theorem projected_secant {r u v w : ℝ} (h : u+v = r) :
    u+w-r = w-v := by linarith

end
end DualBA
