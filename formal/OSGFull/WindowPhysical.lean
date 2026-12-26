import OSGFull.WindowTest
import OSGFull.CloudScene
open Matrix ObsGeom OSG.Cloud OSG.Tracks Finset
noncomputable section
namespace OSG.Window
variable {I E P W : Type} {D : Data I}

def lift (D : Data I) (b : I → Cam) (Y : I → V3) (i : I) :=
  (D.C i).C + (D.C i).Rᵀ *ᵥ atCam (b i) (Y i) - D.P i
def relates (m : Strip D E) (b : I → Cam) (Y : I → V3) (ω u : E → V3) :=
  ∀ i,
    let l := source m i
    let r := target m i
    let e := m.edge i
    let R := Pose.rot (ω e) 1
    Y r = Y l ∧ rel (D.C r) (b r) = R * rel (D.C l) (b l) ∧
      offset (D.C r) (b r) = R *ᵥ offset (D.C l) (b l) + (Pose.left (ω e) 1)⁻¹ *ᵥ u e

theorem world_lift (D : Data I) (b : I → Cam) (Y : I → V3) (i : I) :
    D.P i + lift D b Y i = rel (D.C i) (b i) *ᵥ Y i + offset (D.C i) (b i) :=
  lift_formula _ _ (fun _ : ℝ => b i) (fun _ => Y i) 0

theorem project_lift (D : Data I) (b : I → Cam) (Y : I → V3) (i : I) :
    atCam (D.C i) (D.P i) + (D.C i).R *ᵥ lift D b Y i = atCam (b i) (Y i) := by
  rw [atCam,← mulVec_add,lift,show D.P i-(D.C i).C+
    ((D.C i).C+(D.C i).Rᵀ *ᵥ atCam (b i) (Y i)-D.P i) =
    (D.C i).Rᵀ *ᵥ atCam (b i) (Y i) by abel,mulVec_mulVec,
    Matrix.mul_eq_one_comm.mp (D.C i).rot.1,one_mulVec]

theorem compatible_scene (m : Strip D E) (b : I → Cam) (Y : I → V3) (ω u : E → V3)
    (h : relates m b Y ω u) : valid m (lift D b Y) ω u := by
  intro i
  obtain ⟨hy,hr,ht⟩ := h i
  rw [world_lift,rigidStep,world_lift,hy,hr,ht,mulVec_add,mulVec_mulVec,add_assoc]

variable [Fintype I] [Fintype P] [Fintype W] [DecidableEq W]
def weights (m : P → Strip D E) :=
  ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ p, splitCost (m p) a ≤ ∑ i, a i

theorem incomplete (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (hb : ∀ p, Bounds (m p) (b p) (s p) θ) (H : passing m label b s θ)
    (f : I → V3) (hs : weights m) (hf : transposeForce m f) (he : balance m)
    (x : I → V3) (ω u : E → V3) (hv : ∀ p, valid (m p) x ω u)
    (hd : depth D x) (ha : ∀ e, len (ω e) ≤ θ) :
    0 ≤ (1-D.μ)*size (V D x)^2 + 2 * (∑ i, N D f i ⬝ᵥ V D x i) := by
  have h := (restore m label b s θ H ω u (fun p => x ((m p).slot 0))).trans
    (sum_le_sum fun p _ => (propagated _ _ _ _ (hv p) _ _ _ (hb p) ha).trans
      (strip_bound _ _ _ _ (hv p) hd))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hf,he,mul_zero,sub_zero] at h
  simp only [stacked,adjoint]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hs _ (fun i => sq_nonneg _)) (sub_nonneg.mpr D.contract.le)) _)

def residuals (B : ℝ) (a : I → Cam) (p z : I → V3) (i : I) := camera B (atCam (a i) (p i)) - z i

theorem physical (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (hb : ∀ p, Bounds (m p) (b p) (s p) θ) (H : passing m label b s θ)
    (f : I → V3) (hs : weights m) (hf : transposeForce m f) (he : balance m)
    (A : I → Cam) (Y z : I → V3) (ω u : E → V3) (hv : ∀ p, relates (m p) A Y ω u)
    (hd : ∀ i, |atCam (A i) (Y i) 2 / atCam (D.C i) (D.P i) 2 - 1| ≤ D.ρ)
    (ha : ∀ e, len (ω e) ≤ θ) :
    let r := residuals D.B D.C D.P z
    let r' := residuals D.B A Y z
    let v := r'-r
    let n := N D f
    energy r - energy r' ≤ 2 * size (r-n) * size v - D.μ*size v^2 ∧
    2 * size (r-n) * size v - D.μ*size v^2 ≤ size (r-n)^2 / D.μ := by
  intro r r' v n
  have hh : depth D (lift D A Y) := by
    intro i
    rw [ratio,project_lift]
    exact hd i
  have hq := incomplete m label b s θ hb H f hs hf he _ ω u
    (fun p => compatible_scene _ _ _ _ _ (hv p)) hh ha
  have heq : V D (lift D A Y) = v := by
    funext i
    rw [V,pixel,Cloud.v,project_lift]
    unfold v r r'
    simp [residuals]
  rw [heq] at hq
  have hc := gain r n v _ D.positive hq
  rw [show r+v = r' by unfold v;abel] at hc
  exact hc
end OSG.Window
