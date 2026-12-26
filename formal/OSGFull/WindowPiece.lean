import OSGFull.WindowDeviation
import OSGFull.WindowPrefix
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {k : ℕ}
def model (A D : Fin k → M3) (σ ω : Steps k) (x : Views k) :=
  (∑ i : Fin k, form (A i) (x i.castSucc)) + (∑ i : Fin k, form (D i) (x i.succ)) +
  2 * torque σ ω x

def test (A D : Fin k → M3) (σ ω : Steps k) (z : Views k) (b s θ : ℝ) :=
  let h := loss k θ
  model A D σ ω z - (b*(2*h+h^2)+s*h)*size z^2 - s*h*size ω^2

theorem cast_bound (v : Views k) : size (fun i : Fin k => v i.castSucc) ≤ size v :=
  mono (ss _) (by rw [stacked];exact (adjacent v).1)
theorem succ_bound (v : Views k) : size (fun i : Fin k => v i.succ) ≤ size v :=
  mono (ss _) (by rw [stacked];exact (adjacent v).2)

theorem piece (A D : Fin k → M3) (σ ω : Steps k) (x z : Views k)
    (b s θ : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ θ)
    (hk : (k:ℝ)*θ < 1) (ha : ∀ i, len (ω i) ≤ θ) (hm : ∀ i, len (σ i) ≤ s)
    (hA : ∀ i, fro (A i) ≤ b/2) (hD : ∀ i, fro (D i) ≤ b/2)
    (h0 : x 0 = z 0) (he : ∀ i : Fin k, (x-z) i.succ - (x-z) i.castSucc = ω i ⨯₃ av x i) :
    test A D σ ω z b s θ ≤ model A D σ ω x := by
  let h := loss k θ
  let d := x-z
  have hn : 0 ≤ h := div_nonneg (mul_nonneg (by positivity) ht) (sub_nonneg.mpr hk.le)
  have hd : size d ≤ h * size z := error x z ω θ ht hk ha h0 he
  have h1 := incidences A _ _ _ hA _ _ (cast_bound z) ((cast_bound d).trans hd) (by positivity)
  have h2 := incidences D _ _ _ hD _ _ (succ_bound z) ((succ_bound d).trans hd) (by positivity)
  have h3 := (moment_error σ ω z d s hs hm).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (ss _)) hs)
  have hz : z+d=x := by simp [d]
  have hpoint (i) : z i + d i = x i := congrFun hz i
  simp only [sum_sub_distrib,hpoint] at h1 h2
  rw [hz] at h3
  unfold test model
  dsimp only
  change _ ≤ _
  have h4 := mul_nonneg (mul_nonneg hs hn) (sq_nonneg (size z-size ω))
  unfold h at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]
end OSG.Window
