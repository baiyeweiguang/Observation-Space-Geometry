import Decision.Trim
import Decision.Rig
namespace Decision
noncomputable section
variable {X Y Z : Type*}

def fiber (q : X → Y) (F : X → ℝ) (v : Y → ℝ) :=
  ∀ y, (∀ x, q x=y → v y≤F x) ∧ ∃ x, q x=y ∧ F x=v y

theorem fiber_choice {q : X → Y} {F : X → ℝ} {v : Y → ℝ} (a : fiber q F v)
    (H : Y → ℝ) (x : X) :
    best (fun z => F z+H (q z)) x ↔
    best (fun y => v y+H y) (q x) ∧ F x=v (q x) := by
  constructor
  · intro h
    have e : F x=v (q x) := by
      obtain ⟨z,hz,hf⟩ := (a (q x)).2
      have m : F x+H (q x)≤F z+H (q z) := h z
      rw [hz,hf] at m
      exact le_antisymm (by linarith) ((a (q x)).1 x rfl)
    refine ⟨?_,e⟩
    intro y
    obtain ⟨z,hz,hf⟩ := (a y).2
    have m : F x+H (q x)≤F z+H (q z) := h z
    rwa [hz,hf,e] at m
  · rintro ⟨h,k⟩ z
    have m : v (q x)+H (q x)≤v (q z)+H (q z) := h (q z)
    change F x+H (q x)≤F z+H (q z)
    linarith [(a (q z)).1 z rfl]

theorem fiber_add {q : X → Y} {F : X → ℝ} {v : Y → ℝ} (a : fiber q F v)
    (H : Y → ℝ) : fiber q (fun x => F x+H (q x)) (fun y => v y+H y) := by
  intro y
  constructor
  · intro x hx
    change v y + H y ≤ F x + H (q x)
    rw [hx]
    exact add_le_add_left ((a y).1 x hx) _
  · obtain ⟨x,hx,k⟩ := (a y).2
    exact ⟨x,hx,by simp only [hx,k]⟩

theorem fiber_chain {q : X → Y} {p : Y → Z} {F : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}
    (a : fiber q F v) (b : fiber p v w) : fiber (p ∘ q) F w := by
  intro z
  constructor
  · intro x hx
    exact le_trans ((b z).1 (q x) hx) ((a (q x)).1 x rfl)
  · obtain ⟨y,hy,k⟩ := (b z).2
    obtain ⟨x,hx,l⟩ := (a y).2
    exact ⟨x,by rw [Function.comp_apply,hx,hy],l.trans k⟩

theorem fiber_joint {q : X → Y} {F G : X → ℝ} {u v : Y → ℝ}
    (a : fiber q F u) (b : fiber q G v)
    (hit : ∀ y,∃ x,q x=y ∧ F x=u y ∧ G x=v y) :
    fiber q (fun x => F x+G x) (fun y => u y+v y) := by
  intro y
  constructor
  · intro x hx
    exact add_le_add ((a y).1 x hx) ((b y).1 x hx)
  · obtain ⟨x,hx,i,j⟩ := hit y
    exact ⟨x,hx,by simp only [i,j]⟩

theorem image_scale (x z t : ℝ) (ht : 0<t) : t*x/(t*z)=x/z := by
  rw [mul_div_mul_left _ _ ht.ne']

theorem depth_scale (z t : ℝ) (ht : 0<t) : 0<t*z ↔ 0<z := by
  exact mul_pos_iff_of_pos_left ht

theorem axial_zero {a t u r b : ℝ} (ha : 0<a) (hb : 0<b) :
    2*(r-a)^2+b*(t*r-u*a)^2=0 ↔ r=a ∧ t=u := by
  constructor
  · intro h
    have k := mul_nonneg hb.le (sq_nonneg (t*r-u*a))
    have l : r=a := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    rw [l,sub_self] at h
    have z : b*(t*a-u*a)^2=0 := by linarith
    exact ⟨l,mul_right_cancel₀ ha.ne'
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hb.ne')))⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem separated_fiber (A : X → ℝ) (B : Y → ℝ) (y : Y)
    (h : ∀ z,0≤B z) (hy : B y=0) :
    fiber (Prod.fst : X × Y → X) (fun u => A u.1+B u.2) A := by
  intro x
  constructor
  · intro u hu
    rw [← hu]
    exact le_add_of_nonneg_right (h u.2)
  · exact ⟨(x,y),rfl,by simp [hy]⟩

theorem separated_decisions (A H : X → ℝ) (B : Y → ℝ) (u : X × Y) (y : Y)
    (h : ∀ z,0≤B z) (hy : ∀ z,B z=0 ↔ z=y) :
    best (fun z : X × Y => A z.1+B z.2+H z.1) u ↔
      best (fun x => A x+H x) u.1 ∧ u.2=y := by
  rw [fiber_choice (separated_fiber A B y h ((hy y).mpr rfl)) H]
  exact and_congr_right (fun _ => by simp [hy])

theorem recover_weight {x a b d : ℝ} (hx : x≠0) (h : a*x+d=0) (k : b*x+d=0) :
    a=b := mul_right_cancel₀ hx (by linarith)

end
end Decision
