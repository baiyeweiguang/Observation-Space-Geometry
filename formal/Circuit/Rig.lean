import Circuit.Core
namespace Circuit
noncomputable section

theorem parallel_square (a d y r : ℝ) (ha : 0 < a) :
    y + 2*d*r+a*r^2 = y-d^2/a+a*(r+d/a)^2 := by
  field_simp
  ring

theorem parallel_winner (a d y r : ℝ) (ha : 0<a) (hd : d<0) :
    0 < -d/a ∧ y-d^2/a ≤ y + 2*d*r+a*r^2 := by
  refine ⟨div_pos (neg_pos.mpr hd) ha,?_⟩
  rw [parallel_square a d y r ha]
  exact le_add_of_nonneg_right (by positivity)

theorem opposed_pair (x b r u l : ℝ) :
    (x-r*u-(b-l/2))^2 + (x+r*u-(b+l/2))^2 =
    2*(x-b)^2 + (2*r*u-l)^2/2 := by ring

theorem transverse_square (x b v : ℝ) (hv : 0<v) :
    2*(x-b)^2+(x/v)^2 =
    2*b^2/(1+2*v^2) + (1+2*v^2)/v^2*(x-2*v^2*b/(1+2*v^2))^2 := by
  field_simp
  ring

theorem primary_profile (s u v l : ℝ) (hu : s^2+u^2=1) :
    ((1+v)*s-l)^2/2+((1+v)*u)^2/2+2*(2*(1/8)^2)/(1+2*v^2) =
    l^2/2+(1+v)^2/2-l*s*(1+v)+1/(16*(1+2*v^2)) := by
  field_simp
  linear_combination 1024 * (1+2*v^2)*(1+v)^2*hu

theorem mask_B (s u : ℝ) (hu : s^2+u^2=1) (hs : s≤1/4) :
    32^2+2*16^2-(-32*u)^2/((10-4*s)/3) =
      1024*(3/2-3*(1-s^2)/(10-4*s)) := by
  rw [show (-32*u)^2 = 1024*(1-s^2) by linear_combination 1024 * hu]
  have ht : 0 < 10-4*s := by linarith
  field_simp
  ring

theorem cancel (s t F : ℝ) :
    F + 5*(11/16-(-s-t)^2/10)+(1/2-(1-s^2)/2) =
    55/16 - t^2/2 + F - t*s := by ring

theorem envelope_chain (d s t sp b a : ℝ) (he : d = -t + b*sp - a*sp - s - t*sp)
    (hf : t = b-a) : d = -t-s := by rw [he,hf]; ring

end
end Circuit
