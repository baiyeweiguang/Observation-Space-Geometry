import OSGFull.Chart
import Moments
noncomputable section
open Filter
open scoped Topology
namespace OSG.Jet

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def flat (f : X → ℝ) := f 0 = 0 ∧ HasFDerivAt f (0 : X →L[ℝ] ℝ) 0 ∧
  HasFDerivAt (fderiv ℝ f) (0 : X →L[ℝ] X →L[ℝ] ℝ) 0

theorem cubic {e g : X → ℝ} (he : ContDiffAt ℝ 2 e 0)
    (hg : ContDiffAt ℝ 2 g 0) (hz : e 0 = 0) :
    flat (fun x => (e x * e x) * (e x * g x)) := by
  let a := fun x => e x * e x
  let b := fun x => e x * g x
  have ha : ContDiffAt ℝ 2 a 0 := he.mul he
  have hb : ContDiffAt ℝ 2 b 0 := he.mul hg
  have hz1 : a 0 = 0 := by simp [a,hz]
  have hz2 : b 0 = 0 := by simp [b,hz]
  have hde := he.differentiableAt (by norm_num)
  have hz3 : fderiv ℝ a 0 = 0 := by
    rw [show a = (fun x => e x * e x) from rfl,fderiv_fun_mul hde hde,hz]
    simp
  have h : fderiv ℝ (fun x => a x * b x) =ᶠ[𝓝 0] fun x =>
      a x • fderiv ℝ b x + b x • fderiv ℝ a x := by
    filter_upwards [ha.eventually (by norm_num),hb.eventually (by norm_num)] with x h1 h2
    exact fderiv_fun_mul (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hda := ha.differentiableAt (by norm_num)
  have hdb := hb.differentiableAt (by norm_num)
  change flat (fun x => a x * b x)
  refine ⟨by simp [hz1],?_,?_⟩
  · simpa only [hz1,hz2,zero_smul,add_zero] using hda.hasFDerivAt.mul hdb.hasFDerivAt
  · have d1 := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have d2 := (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have d := (hda.hasFDerivAt.smul d2.hasFDerivAt).add (hdb.hasFDerivAt.smul d1.hasFDerivAt)
    apply HasFDerivAt.congr_of_eventuallyEq _ h
    simp only [hz1,hz2,hz3,zero_smul,zero_add] at d
    convert d using 1
    ext x y
    simp

theorem series {ι : Type} [Fintype ι] (f : ι → X → ℝ)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) (hz : ∀ i, flat (f i)) :
    flat (fun x => ∑ i, f i x) := by
  have he : fderiv ℝ (fun x => ∑ i, f i x) =ᶠ[𝓝 0] fun x => ∑ i, fderiv ℝ (f i) x := by
    have hh : ∀ᶠ x in 𝓝 (0:X), ∀ i, ContDiffAt ℝ 2 (f i) x :=
      eventually_all.mpr fun i => (hf i).eventually (by norm_num)
    filter_upwards [hh] with x hx
    exact fderiv_fun_sum fun i _ => (hx i).differentiableAt (by norm_num)
  refine ⟨Finset.sum_eq_zero fun i _ => (hz i).1,?_,?_⟩
  · simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hz i).2.1)
  · apply HasFDerivAt.congr_of_eventuallyEq _ he
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hz i).2.2)

theorem equality {f g : X → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (h : flat (f - g)) :
    f 0 = g 0 ∧ fderiv ℝ f 0 = fderiv ℝ g 0 ∧
      fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ g) 0 := by
  have hd : fderiv ℝ (f-g) =ᶠ[𝓝 0] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with x h1 h2
    exact fderiv_sub (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have h1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp (hd.self_of_nhds.symm.trans h.2.1.fderiv),?_⟩
  apply sub_eq_zero.mp
  rw [← fderiv_sub h1 h2, ← hd.fderiv_eq,h.2.2.fderiv]
end OSG.Jet
