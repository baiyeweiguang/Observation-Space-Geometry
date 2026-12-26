import OSGFull.LocalBordered
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type} {x : Image A B} {z : Lift A B} {l : Covectors A B}

theorem pivot (g : Cell A B) (h : test x z g ≠ 0) (hn : ∀ r, l r ≠ 0)
    (hl : ∀ r v, l r (restricted (jac x z r) v) = 0) :
    (minor (normal x z l) column g).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro b
  have sol (i : Fin (width g)) : ∃ y, l ⟨g,i⟩ y = b i := by
    obtain ⟨v,hv⟩ : ∃ v, l ⟨g,i⟩ v ≠ 0 := by
      by_contra! hzero
      exact hn ⟨g,i⟩ (ContinuousLinearMap.ext hzero)
    refine ⟨(b i / l ⟨g,i⟩ v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  choose y hy using sol
  obtain ⟨u,hu⟩ := (bijective h).2 (fun e => y e.1 e.2)
  refine ⟨fun j => u (j,(0,0)),?_⟩
  funext i
  have he : jac x z ⟨g,i⟩ (read ⟨g,i⟩ (put g u),fun t => u (i,t)) = y i :=
    funext fun t => congrFun hu (i,t)
  have hh := congrArg (l ⟨g,i⟩) he
  have hk := hl ⟨g,i⟩ (fun t => u (i,t))
  change l ⟨g,i⟩ (jac x z ⟨g,i⟩ (0,fun t => u (i,t))) = 0 at hk
  rw [show (read ⟨g,i⟩ (put g u),fun t => u (i,t)) =
      (read ⟨g,i⟩ (put g u),(0:Depth)) + (0,fun t => u (i,t)) by simp,
      map_add,map_add,hk,add_zero,hy] at hh
  change normal x z l (put g u) ⟨g,i⟩ = b i at hh
  rw [← hh]
  simp [put,map_sum,Finset.sum_apply,mulVec,dotProduct,minor,mul_comm]

theorem tests_of_minors (hr : ∀ r, regular (read r x,z r))
    (hc : ∀ r, compatible (read r x,z r)) (hm : ∀ g, test x z g ≠ 0) :
    ∃ l, Tests x z l := by
  have hd (r : Row A B) :
      finrank ℝ (LinearMap.range (restricted (jac x z r)).toLinearMap) = 11 :=
    hidden_rank (hm r.1) r.2 (hr r) (hc r)
  have hx (r : Row A B) := left_kernel (restricted (jac x z r))
    (by rw [hd];simp [Depth,Index])
  choose l hn hl using hx
  exact ⟨l,hr,hd,fun r => full_rank (hm r.1) r.2,hn,hl,fun g => pivot g (hm g) hn hl⟩
end OSG.LocalFamily
