import OSGFull.WindowTrack
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I E : Type} {D : Data I}
def V (D : Data I) (x : I → V3) (i : I) :=
  pixel D.B (D.C i) (D.P i) (x i)
def pullback (D : Data I) (v : I → V3) (i : I) :=
  (J D.B (D.C i) (D.P i))⁻¹ *ᵥ v i
def N (D : Data I) (f : I → V3) (i : I) :=
  normforce D.B (D.C i) (D.P i) (f i)
def depth (D : Data I) (x : I → V3) :=
  ∀ i, |ratio (D.C i) (D.P i) (x i)-1| ≤ D.ρ
def splitCost (m : Strip D E) (a : I → ℝ) :=
  ∑ i, (m.α i * a (source m i) + m.γ i * a (target m i))
def work (m : Strip D E) (y : I → V3) :=
  ∑ i, m.σ i ⬝ᵥ (y (target m i) - y (source m i))
def moment (m : Strip D E) (ω u : E → V3) :=
  ∑ i, m.σ i ⬝ᵥ rigidPart m ω u i

theorem adjoint (D : Data I) (v f : I → V3) (i : I) :
    N D f i ⬝ᵥ v i = f i ⬝ᵥ pullback D v i := by
  rw [pullback,dotProduct_mulVec,← mulVec_transpose];rfl

theorem row_bound (D : Data I) (x : I → V3) (hd : depth D x)
    (i : I) (f : V3) (a q : ℝ) (ha : 0 ≤ a) (hq : 0 < q) :
    form (matrix D.B (D.C i) (D.P i) f ((1-D.μ)*a) D.ρ q) (x i) ≤
    (1-D.μ)*(a*len (V D x i)^2) + 2*(f ⬝ᵥ pullback D (V D x) i) - 2*(f ⬝ᵥ x i) := by
  rw [← mul_assoc,pullback,dotProduct_mulVec,← mulVec_transpose]
  exact incidence_bound _ _ _ _ _ _ _ _ D.baseline (D.visible _)
    (mul_nonneg (sub_nonneg.mpr D.contract.le) ha) hq D.radius D.safe (hd _)

theorem angular_sum (m : Strip D E) (x : I → V3) (ω u : E → V3)
    (hv : valid m x ω u) :
    work m x = moment m ω u + torque m.σ (turns m ω) (x ∘ m.slot) := by
  rw [work,moment,torque,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [actual _ _ _ _ hv,dotProduct_add,triple_product_permutation (m.σ i) (turns m ω i),
    triple_product_permutation (turns m ω i)]

theorem strip_bound (m : Strip D E) (x : I → V3) (ω u : E → V3)
    (hv : valid m x ω u) (hd : depth D x) :
    model (left m) (right m) m.σ (turns m ω) (x ∘ m.slot) ≤
      (1-D.μ)*splitCost m (fun i => len (V D x i)^2) +
      2*work m (pullback D (V D x)) - 2*moment m ω u := by
  have h :
      (∑ i, (form (left m i) (x (source m i)) + form (right m i) (x (target m i)))) ≤
      (1-D.μ)*splitCost m (fun i => len (V D x i)^2) +
      2*work m (pullback D (V D x)) - 2*work m x := by
    unfold splitCost work
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have h1 := row_bound D x hd (source m i) (-m.σ i) _ _ (m.hα i) (m.hq i)
    have h2 := row_bound D x hd (target m i) (m.σ i) _ _ (m.hγ i) (m.hr i)
    simp only [neg_dotProduct,dotProduct_sub,left,right] at h1 h2 ⊢
    linarith only [h1,h2]
  rw [sum_add_distrib,angular_sum _ _ _ _ hv] at h
  unfold model
  simp only [source,target,Function.comp_apply] at h ⊢
  linarith only [h]
end OSG.Window
