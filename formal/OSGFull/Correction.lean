import OSGFull.Variation
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Asymptotics Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace OSG.Small
variable {ι X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {l : Filter ι} {e : ι → ℝ} {k : ℕ}

theorem rate.tr {A : ι → X →L[ℝ] Y} (h : rate l e k A) :
    rate l e k (fun i => adjoint (A i)) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  apply IsBigO.of_bound C
  simpa using hC

theorem curvature (f : X → Y) (n : Y) (d v : X) :
    ⟪adjoint (fderiv ℝ (fderiv ℝ f) 0 d) n,v⟫_ℝ =
    ⟪n,fderiv ℝ (fderiv ℝ f) 0 d v⟫_ℝ := adjoint_inner_left _ _ _

theorem expansion (A J H : X →L[ℝ] Y) (c : X) (y b n : Y)
    (hc : adjoint J (J c) = -(adjoint J b + adjoint H n)) :
    adjoint A y =
    adjoint J (y-b-J c) + adjoint H (y-n) + adjoint (A-J-H) y := by
  simp only [map_sub,hc,sub_apply]
  abel

set_option maxHeartbeats 900000 in
theorem small_stress (f : X → Y) (y : ι → Y) (d c : ι → X) (R : X →L[ℝ] X)
    (hf : ContDiffAt ℝ 3 f 0) (he : Tendsto e l (𝓝 0))
    (hr : rate l e 1 (fun i => f 0-y i))
    (hi : ∀ v, R (adjoint (fderiv ℝ f 0) (fderiv ℝ f 0 v)) = v)
    (hd : ∀ i, adjoint (fderiv ℝ f 0) (fderiv ℝ f 0 (d i)) =
      -adjoint (fderiv ℝ f 0) (f 0-y i))
    (hc : ∀ i, adjoint (fderiv ℝ f 0) (fderiv ℝ f 0 (c i)) =
      -(adjoint (fderiv ℝ f 0) (f (d i)-y i) +
        adjoint (fderiv ℝ (fderiv ℝ f) 0 (d i)) (f 0-y i + fderiv ℝ f 0 (d i)))) :
    rate l e 2 c ∧ rate l e 3 (fun i =>
      adjoint (fderiv ℝ f (d i+c i)) (f (d i+c i)-y i)) := by
  let J := fderiv ℝ f 0
  let H := fderiv ℝ (fderiv ℝ f) 0
  let n := fun i => f 0 - y i + J (d i)
  have h₂ : ContDiffAt ℝ 2 f 0 := hf.of_le (by norm_num)
  have hJ : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  have hdd : rate l e 1 d := by
    have ha := ((hr.map (adjoint J)).neg).map R
    have hh : (fun i => R (-adjoint J (f 0-y i))) = d := by
      funext i
      exact (congrArg R (hd i)).symm.trans (hi _)
    rwa [hh] at ha
  have hn : rate l e 1 n := hr.plus (hdd.map J)
  have hrd : rate l e 2 (fun i => (f (d i)-y i)-n i) := by
    have eq : (fun i => f (d i)-f 0-J (d i)) = (fun i => (f (d i)-y i)-n i) := by
      funext i
      unfold n
      abel
    rw [← eq]
    exact hdd.remainder h₂ he
  have hcc : rate l e 2 c := by
    have hq := ((hrd.map (adjoint J)).plus ((hdd.map H).tr.eval hn)).neg.map R
    have eq : (fun i => R (-(adjoint J (f (d i)-y i-n i)+adjoint (H (d i)) (n i)))) = c := by
      funext i
      have hz : adjoint J (n i) = 0 := by
        unfold n J
        rw [map_add,hd,add_neg_cancel]
      rw [map_sub,hz,sub_zero]
      exact (congrArg R (hc i)).symm.trans (hi _)
    rw [← eq]
    exact hq
  refine ⟨hcc,?_⟩
  let p := fun i => d i+c i
  let r := fun i => f (p i)-y i
  have hp : rate l e 1 p := hdd.plus (hcc.linear he)
  have hs : rate l e 3 (fun i => r i - (f (d i)-y i) - J (c i)) := by
    simp only [r,p,sub_sub_sub_cancel_right]
    exact hdd.shift h₂ he (hcc.linear he) hcc
  have hu : rate l e 2 (fun i => r i-n i) := by
    have eq : (fun i => r i-n i) = (fun i => f (p i)-f 0-J (p i)+ J (c i)) := by
      funext i
      simp only [n,r,p,map_add]
      abel
    rw [eq]
    exact (hp.remainder h₂ he).plus (hcc.map J)
  have hv : rate l e 1 r := by
    simpa only [sub_add_cancel] using (hu.linear he).plus hn
  have hw : rate l e 2 (fun i => fderiv ℝ f (p i)-J-H (d i)) := by
    have eq : (fun i => fderiv ℝ f (p i)-J-H (d i)) =
        (fun i => fderiv ℝ f (p i)-J-H (p i)+H (c i)) := by
      funext i
      simp only [p,map_add]
      abel
    rw [eq]
    exact (hp.remainder hJ he).plus (hcc.map H)
  have hg := ((hs.map (adjoint J)).plus ((hdd.map H).tr.eval hu)).plus (hw.tr.eval hv)
  have hfinal : (fun i => adjoint (fderiv ℝ f (p i)) (r i)) =
      (fun i => adjoint J (r i-(f (d i)-y i)-J (c i)) + adjoint (H (d i)) (r i-n i) +
      adjoint (fderiv ℝ f (p i)-J-H (d i)) (r i)) :=
    funext fun i => expansion _ _ _ _ _ _ _ (hc i)
  rw [← hfinal] at hg
  exact hg
end OSG.Small
