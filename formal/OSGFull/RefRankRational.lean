import OSGFull.RefRankGeneric
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {f g : X → ℝ}

/-- One rational formula, with no pole at the specified witness. -/
def RatAt (x : X) (f : X → ℝ) :=
  ∃ p q, Poly p ∧ Poly q ∧ q x ≠ 0 ∧ ∀ y, q y ≠ 0 → f y = p y / q y

theorem Poly.rat (h : Poly f) (x : X) : RatAt x f :=
  ⟨f,_,h,.const 1,one_ne_zero,fun _ _ => (div_one _).symm⟩

theorem RatAt.const (x : X) (c : ℝ) : RatAt x (fun _ => c) := (Poly.const c).rat x
theorem RatAt.linear (x : X) (l : X →L[ℝ] ℝ) : RatAt x l := (Poly.linear l).rat x

theorem RatAt.ne (hf : RatAt x f) (hn : f x ≠ 0) : Generic (fun y => f y ≠ 0) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  have h : p x ≠ 0 := by
    intro hz
    rw [he x hx,hz,zero_div] at hn
    exact hn rfl
  refine ⟨_,hp.mul hq,⟨x,mul_ne_zero h hx⟩,fun y hy => ?_⟩
  dsimp only
  rw [he y (right_ne_zero_of_mul hy)]
  exact div_ne_zero (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)

theorem RatAt.add (hf : RatAt x f) (hg : RatAt x g) :
    RatAt x (fun y => f y + g y) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  obtain ⟨u,v,hu,hv,hy,ha⟩ := hg
  refine ⟨_,_,(hp.mul hv).add (hu.mul hq),hq.mul hv,mul_ne_zero hx hy,fun y h => ?_⟩
  have hq' := left_ne_zero_of_mul h
  have hv' := right_ne_zero_of_mul h
  dsimp only
  rw [he y hq',ha y hv']
  field_simp

theorem RatAt.mul (hf : RatAt x f) (hg : RatAt x g) :
    RatAt x (fun y => f y * g y) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  obtain ⟨u,v,hu,hv,hy,ha⟩ := hg
  refine ⟨_,_,hp.mul hu,hq.mul hv,mul_ne_zero hx hy,fun y h => ?_⟩
  dsimp only
  rw [he y (left_ne_zero_of_mul h),ha y (right_ne_zero_of_mul h),div_mul_div_comm]

theorem RatAt.neg (hf : RatAt x f) : RatAt x (fun y => -f y) := by
  simpa using (RatAt.const x (-1)).mul hf

theorem RatAt.sub (hf : RatAt x f) (hg : RatAt x g) :
    RatAt x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem RatAt.inv (hf : RatAt x f) (hn : f x ≠ 0) :
    RatAt x (fun y => (f y)⁻¹) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  have h : p x ≠ 0 := by
    intro hz
    rw [he x hx,hz,zero_div] at hn
    exact hn rfl
  refine ⟨_,_,hq.mul hq,hp.mul hq,mul_ne_zero h hx,fun y hy => ?_⟩
  have hn' := right_ne_zero_of_mul hy
  dsimp only
  rw [he y hn',inv_div,mul_div_mul_right _ _ hn']

theorem RatAt.sum {I : Type} (s : Finset I) (f : I → X → ℝ) (hf : ∀ i, RatAt x (f i)) :
    RatAt x (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatAt.const x 0
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i).add ih

theorem RatAt.product {I : Type} (s : Finset I) (f : I → X → ℝ) (hf : ∀ i, RatAt x (f i)) :
    RatAt x (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatAt.const x 1
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hf i).mul ih

end OSG.RefRank
