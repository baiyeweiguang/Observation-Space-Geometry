import ObsGeom.RayOblique

noncomputable section
namespace ObsGeom

/-- One coordinate of two transverse corrections in the collinear-axes case. -/
theorem rp_line {a b : ℝ} (hn : a^2+b^2=1) (r d : ℝ) :
    (∃ u v, a*u-b*v=r ∧ u^2+v^2 ≤ d) ↔ r^2 ≤ d := by
  constructor
  · rintro ⟨u,v,rfl,h⟩
    have H := ro_split a b u v
    rw [hn,one_mul] at H
    linarith [sq_nonneg (b*u+a*v)]
  · intro h
    refine ⟨a*r,-b*r,?_,?_⟩
    · linarith [congrArg (fun s : ℝ => s*r) hn]
    · linarith [congrArg (fun s : ℝ => s*r^2) hn]

theorem rp_affine {a b d : ℝ} (hd : d ≠ 0) (l : ℝ) :
    a-b=l*d ↔ l=(a-b)/d := by
  rw [eq_div_iff hd,eq_comm]

def rpAtom (a b c d x y : ℝ) := a*(x^2+y^2)-2*(b*x+c*y)+d

theorem rp_atom (u v h x y : ℝ) :
    (u-h*x)^2+(v-h*y)^2 = rpAtom (h^2) (h*u) (h*v) (u^2+v^2) x y := by
  unfold rpAtom
  ring

theorem rp_join (a b c d A B C D x y : ℝ) :
    rpAtom a b c d x y + rpAtom A B C D x y =
    rpAtom (a+A) (b+B) (c+C) (d+D) x y := by
  unfold rpAtom
  ring

theorem rp_square {a : ℝ} (ha : 0 < a) (b c d x y : ℝ) :
    rpAtom a b c d x y =
    d-(b^2+c^2)/a + a*((x-b/a)^2+(y-c/a)^2) := by
  unfold rpAtom
  field_simp
  ring

theorem rp_hide {a : ℝ} (ha : 0 < a) (b c d t : ℝ) :
    (∃ x y, rpAtom a b c d x y ≤ t) ↔ d-(b^2+c^2)/a ≤ t := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [rp_square ha] at h
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg ha.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))) h
  · intro h
    refine ⟨b/a,c/a,?_⟩
    rw [rp_square ha]
    simpa using h

theorem rp_roll {x y : ℝ} (h : x^2+y^2=1) (u v b c : ℝ) :
    (u+x*b-y*c)^2+(v+y*b+x*c)^2 =
      u^2+v^2+b^2+c^2+2*(u*b+v*c)*x+2*(v*b-u*c)*y := by
  linarith [congrArg (fun s : ℝ => s*(b^2+c^2)) h]

theorem rp_circle {b c r : ℝ} (hr : 0 < r) (he : r^2=b^2+c^2) (d t : ℝ) :
    (∃ x y, x^2+y^2=1 ∧ d+b*x+c*y ≤ t) ↔ d-r ≤ t := by
  constructor
  · rintro ⟨x,y,h,hv⟩
    have hp : (b*x+c*y)^2 ≤ r^2 := by
      rw [he]
      linarith [sq_nonneg (b*y-c*x),congrArg (fun s : ℝ => s*(b^2+c^2)) h]
    have hh : -r ≤ b*x+c*y := by
      by_contra! hj
      linarith [mul_pos (show 0 < -(b*x+c*y)-r by linarith)
        (show 0 < -(b*x+c*y)+r by linarith)]
    linarith
  · intro h
    refine ⟨-b/r,-c/r,?_,?_⟩
    · field_simp
      linarith
    · have hh : b*(-b/r)+c*(-c/r) = -r := by field_simp; linarith
      linarith

end ObsGeom
