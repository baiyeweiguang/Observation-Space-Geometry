import Observable.Access
import Mathlib.LinearAlgebra.Span.Basic
namespace Observable
noncomputable section
variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

def row (p b : V →ₗ[ℝ] ℝ) (x : V) := p - (p x / b x) • b

theorem row_value (p b : V →ₗ[ℝ] ℝ) (x y : V) :
    row p b x y=p y-(p x / b x)*b y := by simp [row]

theorem row_ratio (p b : V →ₗ[ℝ] ℝ) (x y : V) (h : b y≠0) :
    row p b x y=0 ↔ p y/b y=p x/b x := by
  rw [row_value,sub_eq_zero,div_eq_iff h]

theorem row_anchor (p b : V →ₗ[ℝ] ℝ) (x : V) (h : b x≠0) : row p b x x=0 :=
  (row_ratio p b x x h).mpr rfl

theorem signed_shape (p : I → ℝ) (q : I → ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∀ i,q i/b=p i/a) ↔ ∃ t : ℝ,0<t ∧ b=t*a ∧ ∀ i,q i=t*p i := by
  constructor
  · intro h
    refine ⟨b/a,by positivity,by field_simp,?_⟩
    intro i
    rw [(div_eq_iff hb.ne').mp (h i)]
    ring
  · rintro ⟨t,ht,rfl,h⟩ i
    rw [h i,normalized_ray ht]

theorem selected_complete (p b : I → V →ₗ[ℝ] ℝ) (x y : V) (T : Set I)
    (hy : ∀ i,b i y≠0)
    (hspan : ∀ i,row (p i) (b i) x ∈
      Submodule.span ℝ ((fun j => row (p j) (b j) x) '' T))
    (h : ∀ i ∈ T,p i y/b i y=p i x/b i x) : ∀ i,p i y/b i y=p i x/b i x := by
  let K : Submodule ℝ (V →ₗ[ℝ] ℝ) :=
    { carrier := {f | f y=0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; change a y=0 at ha; change b y=0 at hb
                     change a y+b y=0; rw [ha,hb,add_zero]
      smul_mem' := by intro a f hf; change f y=0 at hf
                      change a*f y=0; rw [hf,mul_zero] }
  have sub : Submodule.span ℝ ((fun j => row (p j) (b j) x) '' T) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (row_ratio (p j) (b j) x y (hy j)).mpr (h j hj)
  intro i
  exact (row_ratio (p i) (b i) x y (hy i)).mp (sub (hspan i))

theorem rational_restore {n a m b : ℝ} (ha : a≠0)
    (h : n-(m/b)*a=0) : n/a=m/b := (div_eq_iff ha).mpr (sub_eq_zero.mp h)

end
end Observable
