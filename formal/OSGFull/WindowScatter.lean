import OSGFull.WindowPhysical
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I E P : Type} {D : Data I} [Fintype I] [DecidableEq I] [Fintype P]

def nodal (m : Strip D E) (j : I) := ∑ i,
  ((if target m i = j then m.σ i else (0:V3)) - (if source m i = j then m.σ i else (0:V3)))

def mass (m : Strip D E) (j : I) := ∑ i,
  ((if source m i = j then m.α i else 0) + (if target m i = j then m.γ i else 0))

def forces (m : P → Strip D E) (j : I) := ∑ p, nodal (m p) j

theorem scatter (m : P → Strip D E) : transposeForce m (forces m) := by
  intro y
  simp only [forces,sum_dotProduct]
  rw [sum_comm (f := fun i p => nodal (m p) i ⬝ᵥ y i)]
  apply sum_congr rfl
  intro p _
  simp only [work,nodal,sum_dotProduct]
  rw [sum_comm (f := fun i j =>
    ((if target (m p) j = i then (m p).σ j else (0:V3)) -
    (if source (m p) j = i then (m p).σ j else (0:V3))) ⬝ᵥ y i)]
  apply sum_congr rfl
  intro j _
  have hd (a b : I) (u v : V3) : (if a=b then u else 0) ⬝ᵥ v = if a=b then u ⬝ᵥ v else 0 := by
    by_cases h : a=b <;> simp [h]
  simp [sub_dotProduct,hd,sum_sub_distrib,dotProduct_sub]

theorem split_mass (m : Strip D E) (a : I → ℝ) :
    splitCost m a = ∑ j, mass m j * a j := by
  simp only [mass,sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [add_mul,ite_mul,sum_add_distrib]

theorem shares (m : P → Strip D E) (h : ∀ j, ∑ p, mass (m p) j ≤ 1) : weights m := by
  intro a ha
  simp only [split_mass]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (ha _) (h _)

theorem window_certificate {W : Type} [Fintype W] [DecidableEq W]
    (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (hb : ∀ p, Bounds (m p) (b p) (s p) θ) (H : passing m label b s θ)
    (hs : ∀ i, ∑ p, mass (m p) i ≤ 1) (he : balance m)
    (A : I → Cam) (Y z : I → V3) (ω u : E → V3) (hv : ∀ p, relates (m p) A Y ω u)
    (hd : ∀ i, |atCam (A i) (Y i) 2 / atCam (D.C i) (D.P i) 2 - 1| ≤ D.ρ)
    (ha : ∀ e, len (ω e) ≤ θ) :
    let r := residuals D.B D.C D.P z
    let r' := residuals D.B A Y z
    let v := r'-r
    let n := N D (forces m)
    energy r - energy r' ≤ 2 * size (r-n) * size v - D.μ*size v^2 ∧
    2 * size (r-n) * size v - D.μ*size v^2 ≤ size (r-n)^2 / D.μ :=
  physical m label b s θ hb H _ (shares m hs) (scatter m) he A Y z ω u hv hd ha
end OSG.Window
