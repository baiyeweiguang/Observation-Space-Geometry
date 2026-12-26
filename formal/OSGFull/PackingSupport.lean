import OSGFull.PackingCells
open ObsGeom Set Metric
noncomputable section
namespace OSG.Packing
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
def sq (v : Vec) := ∑ i, (v i)^2
theorem norm_square (v : Vec) : ‖v‖^2 ≤ sq v := by
  have h : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) h).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) h).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun i => (v i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

def slope (f : A × Vec → ℝ) (a : A) (x : Vec) : Vec :=
  fun i => fderiv ℝ f (a,x) (0,Pi.single i 1)

theorem decompose (f : A × Vec → ℝ) (a : A) (x v : Vec) :
    fderiv ℝ f (a,x) (0,v) = saEval (slope f a x) v := by
  let L := (fderiv ℝ f (a,x)).comp (ContinuousLinearMap.inr ℝ A Vec)
  have h := congrArg L ((Pi.basisFun ℝ (Fin 5)).sum_repr v)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem support (f : A × Vec → ℝ) (T : Set A) (hc : IsCompact T)
    (hf : ∀ a ∈ T, ∀ x ∈ cube, ContDiffAt ℝ 2 f (a,x)) :
    ∃ G C : ℝ, 0 ≤ G ∧ 0 ≤ C ∧ ∀ a ∈ T, ∀ x ∈ cube,
      (∀ i, |slope f a x i| ≤ G) ∧ ∀ y ∈ cube,
      f (a,y) ≤ f (a,x) + saEval (slope f a x) (y-x) + C*sq (y-x) := by
  let S := T ×ˢ cube
  have hs : IsCompact S := hc.prod isCompact_Icc
  have hd (z : A × Vec) (hz : z ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    (hf z.1 hz.1 z.2 hz.2).fderiv_right (by norm_num)
  obtain ⟨g,hg⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
  obtain ⟨c,hc'⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f))
    (fun z hz => ((hd z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
  let C := max 0 c
  have hn : 0 ≤ C := le_max_left _ _
  refine ⟨max 0 g,C,le_max_left _ _,hn,fun a ha x hx => ⟨fun i => ?_,fun y hy => ?_⟩⟩
  · have e := (fderiv ℝ f (a,x)).le_opNorm ((0:A),Pi.single i 1)
    simp only [Real.norm_eq_abs,Prod.norm_def,norm_zero,Pi.norm_single,norm_one,
      max_eq_right zero_le_one,mul_one] at e
    exact e.trans ((hg _ ⟨ha,hx⟩).trans (le_max_right _ _))
  let V := ({a} : Set A) ×ˢ (cube ∩ closedBall x ‖y-x‖)
  have cv : Convex ℝ V := (show Convex ℝ ({a} : Set A) from convex_singleton a).prod
    ((convex_Icc _ _).inter (convex_closedBall _ _))
  have va : (a,x) ∈ V := ⟨rfl,hx,mem_closedBall_self (norm_nonneg _)⟩
  have vb : (a,y) ∈ V := ⟨rfl,hy,by simp [mem_closedBall,dist_eq_norm]⟩
  have inc (z : A × Vec) (hz : z ∈ V) : z ∈ S := ⟨by rw [show z.1=a from hz.1];exact ha,hz.2.1⟩
  have he (z : A × Vec) (hz : z ∈ V) : ‖fderiv ℝ f z-fderiv ℝ f (a,x)‖ ≤ C*‖y-x‖ := by
    have h := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z (inc _ hz)).differentiableAt (by norm_num))
      (fun z hz => (hc' z (inc _ hz)).trans (le_max_right 0 c)) va hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hn)
    have e := mem_closedBall.mp hz.2.2
    simpa [Prod.norm_def,show z.1=a from hz.1,dist_eq_norm] using e
  have e := cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z.1 (inc _ hz).1 z.2 (inc _ hz).2).differentiableAt (by norm_num)) he va vb
  rw [show (a,y)-(a,x) = ((0:A),y-x) by simp, decompose,Real.norm_eq_abs,
    show ‖((0:A),y-x)‖=‖y-x‖ by simp [Prod.norm_def]] at e
  nlinarith [(le_abs_self _).trans e,mul_le_mul_of_nonneg_left (norm_square (y-x)) hn]
end OSG.Packing
