import OSGFull.ManyValue
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many

theorem tangent_sub {R : Type} [Fintype R] [DecidableEq R] (A : Table R) (v : V3) :
    tangential A v = D A * norm2 v - normal A (A *ᵥ v) := by
  rw [tangential,L,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v Aᵀ,
    vecMul_transpose]
  rfl

theorem rank_one (a : Fin 1 → View) (e : Fin 1 → ℝ) (v : V3) :
    D (axes a) = 1 ∧ normal (axes a) e = e 0 ^2 ∧
      tangential (axes a) v = norm2 (crossProduct (axis (a 0)) v) := by
  have hd : D (axes a) = 1 := by rw [D,det_fin_one];exact norm_axis _
  have hn (d : Fin 1 → ℝ) : normal (axes a) d = d 0 ^2 := by
    simp [normal,adjugate_fin_one,dotProduct,sq]
  refine ⟨hd,hn _,?_⟩
  rw [tangent_sub,hd,hn,norm2,norm2,cross_dot_cross,norm_axis,dotProduct_comm v (axis (a 0))]
  change 1 * (v ⬝ᵥ v) - (axis (a 0) ⬝ᵥ v)^2 = _
  ring

theorem two_normal (a : Fin 2 → View) (e : Fin 2 → ℝ) :
    let c := axis (a 0) ⬝ᵥ axis (a 1)
    D (axes a) = 1-c^2 ∧
    normal (axes a) e = e 0^2+e 1^2-2*c*e 0*e 1 := by
  intro c
  have h (i j) : G (axes a) i j = axis (a i) ⬝ᵥ axis (a j) := rfl
  constructor
  · rw [D,det_fin_two,h,h,h,h,norm_axis,norm_axis,dotProduct_comm (axis (a 1))]
    unfold c
    ring
  · rw [normal,adjugate_fin_two,h,h,h,h,norm_axis,norm_axis,dotProduct_comm (axis (a 1))]
    change e ⬝ᵥ !![1,-c;-c,1] *ᵥ e = _
    simp [dotProduct,mulVec,Fin.sum_univ_two]
    ring

theorem two_tangent (a : Fin 2 → View) (v : V3) :
    tangential (axes a) v = (v ⬝ᵥ crossProduct (axis (a 0)) (axis (a 1)))^2 := by
  let M : M3 := ![v,axis (a 0),axis (a 1)]
  have h (i j : Fin 3) : (M*Mᵀ) i j = M i ⬝ᵥ M j := rfl
  rw [tangent_sub,(two_normal a _).2,(two_normal a 0).1,triple_product_eq_det]
  change _ = M.det^2
  rw [show M.det^2 = (M*Mᵀ).det by rw [det_mul,det_transpose,sq],det_fin_three]
  have he (i) : (axes a *ᵥ v) i = axis (a i) ⬝ᵥ v := rfl
  simp only [h,he,norm2]
  simp [M,norm_axis,dotProduct_comm]
  ring

end OSG.Many
