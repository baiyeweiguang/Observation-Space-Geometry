import OSGFull.CloudPullback
import OSGFull.CloudEquilibrium
open Matrix ObsGeom Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E I : Type} {T : E → Type} [Fintype E] [Fintype I] [DecidableEq I]
  [∀ e, Fintype (T e)] {P : I → V3}

def equilibriumForce (m : ∀ e, Link I (T e) P) (i : I) := ∑ e, nodalForce (m e) i
def baseNormal (B : ℝ) (a : I → Cam) (m : ∀ e, Link I (T e) P) (i : I) :=
  (J B (a i) (P i))⁻¹ᵀ *ᵥ equilibriumForce m i

def compatible (m : ∀ e, Link I (T e) P) (d : I → X → V3) (w u : E → X → V3) :=
  ∀ e j, ∀ᶠ s in 𝓝 0, P ((m e).r j)+d ((m e).r j) s =
    rigidStep (P ((m e).l j)) (d ((m e).l j) s) (w e s) (u e s)

omit [Fintype E] [Fintype I] [DecidableEq I] in
theorem restrict_motion (m : ∀ e, Link I (T e) P) (d : I → X → V3)
    (w u : E → X → V3) (h : compatible m d w u) (v : X) (e : E) :
    edgeCurve (m e) (fun i => d i ∘ line v) (w e ∘ line v) (u e ∘ line v) := by
  have hl : Tendsto (line v) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,line_zero] using (line_rate v 0).continuousAt
  exact fun j => hl.eventually (h e j)

theorem angular (m : ∀ e, Link I (T e) P) (d : I → X → V3)
    (w u : E → X → V3) (h : compatible m d w u)
    (hd : ∀ i, ContDiffAt ℝ 2 (d i) 0) (hd0 : ∀ i, d i 0 = 0)
    (hw : ∀ e, ContDiffAt ℝ 2 (w e) 0) (hw0 : ∀ e, w e 0 = 0)
    (hu : ∀ e, ContDiffAt ℝ 2 (u e) 0) (v : X) :
    ∑ i, equilibriumForce m i ⬝ᵥ acc (d i ∘ line v) =
      2 * ∑ e, ∑ j, momentTerm (m e) (fun i => fderiv ℝ (d i) 0 v) (fderiv ℝ (w e) 0 v) j := by
  simp only [equilibriumForce,sum_dotProduct]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hs := edge_second (m e) _ _ _ (restrict_motion m d w u h v e)
    (fun i => restrict_smooth _ (hd i) v) (restrict_smooth _ (hw e) v)
    (restrict_smooth _ (hu e) v) (fun i => by simp [line_zero,hd0]) (by simp [line_zero,hw0])
  simpa only [velocity _ (hw e),fun i => velocity (d i) (hd i) v] using hs

theorem normal_curvature (m : ∀ e, Link I (T e) P) (B : ℝ) (a : I → Cam)
    (z : I → V3) (d : I → X → V3) (w u : E → X → V3)
    (hb : 0 < B) (hz : ∀ i, 0 < atCam (a i) (P i) 2)
    (h : compatible m d w u)
    (hd : ∀ i, ContDiffAt ℝ 2 (d i) 0) (hd0 : ∀ i, d i 0 = 0)
    (hw : ∀ e, ContDiffAt ℝ 2 (w e) 0) (hw0 : ∀ e, w e 0 = 0)
    (hu : ∀ e, ContDiffAt ℝ 2 (u e) 0) (v : X) :
    let r := fun i => pull B (a i) (P i) (z i) (d i)
    let y := fun i => fderiv ℝ (d i) 0 v
    let θ := fun e => fderiv ℝ (w e) 0 v
    (∑ i, baseNormal B a m i ⬝ᵥ fderiv ℝ (fderiv ℝ (r i)) 0 v v) =
      2 * (∑ e, ∑ j, momentTerm (m e) y (θ e) j) +
      2 * (∑ i, (beta (a i) (P i) ⬝ᵥ y i) * (equilibriumForce m i ⬝ᵥ y i)) := by
  intro r y θ
  have ha := angular m d w u h hd hd0 hw hw0 hu v
  change _ = 2 * (∑ e, ∑ j, momentTerm (m e) y (θ e) j) at ha
  rw [← ha,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs := depth_curvature B (a i) (P i) (equilibriumForce m i) (d i ∘ line v)
    hb (hz i) (restrict_smooth _ (hd i) v) (by simp [line_zero,hd0])
  unfold r
  rw [along_image _ _ _ _ _ (hz i) (hd i) (hd0 i) v,← mul_assoc]
  simpa only [velocity _ (hd i),baseNormal,y] using hs
end OSG.Cloud
