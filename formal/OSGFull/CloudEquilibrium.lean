import OSGFull.CloudMotion
import OSGFull.CloudDepth
open Matrix ObsGeom Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud

variable {I T : Type} [Fintype T]

structure Link (I T : Type) [Fintype T] (P : I → V3) where
  l : T → I
  r : T → I
  S : T → V3
  shared : ∀ j, P (l j) = P (r j)
  balanced : ∑ j, S j = 0
  moment : ∑ j, P (l j) ⨯₃ S j = 0

variable {P : I → V3}
def nodalForce [DecidableEq I] (e : Link I T P) (i : I) :=
  ∑ j, ((if e.r j = i then e.S j else (0:V3)) - (if e.l j = i then e.S j else (0:V3)))

theorem discrete_parts [Fintype I] [DecidableEq I] (e : Link I T P) (u : I → V3) :
    ∑ i, nodalForce e i ⬝ᵥ u i = ∑ j, e.S j ⬝ᵥ (u (e.r j) - u (e.l j)) := by
  simp only [nodalForce,sum_dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hit (a b : I) (p q : V3) : (if a = b then p else 0) ⬝ᵥ q = if a=b then p ⬝ᵥ q else 0 := by
    by_cases h : a=b <;> simp [h]
  simp [sub_dotProduct,Finset.sum_sub_distrib,hit,dotProduct_sub]

theorem cancel (e : Link I T P) (a b : V3) :
    ∑ j, e.S j ⬝ᵥ (-(P (e.l j) ⨯₃ a) + b) = 0 := by
  have h (j : T) : e.S j ⬝ᵥ (-(P (e.l j) ⨯₃ a) + b) =
      (P (e.l j) ⨯₃ e.S j) ⬝ᵥ a + e.S j ⬝ᵥ b := by
    rw [← cross_anticomm,neg_neg,dotProduct_add,triple_product_permutation,dotProduct_comm a]
  simp only [h,Finset.sum_add_distrib,← sum_dotProduct,e.moment,e.balanced,zero_dotProduct,add_zero]

def edgeCurve (e : Link I T P) (d : I → ℝ → V3) (w u : ℝ → V3) :=
  ∀ j, ∀ᶠ t in 𝓝 0, P (e.r j)+d (e.r j) t =
    rigidStep (P (e.l j)) (d (e.l j) t) (w t) (u t)

def momentTerm (e : Link I T P) (y : I → V3) (θ : V3) (j : T) :=
  e.S j ⬝ᵥ (θ ⨯₃ mid (y (e.l j)) (y (e.r j)))

theorem edge_second [Fintype I] [DecidableEq I] (e : Link I T P)
    (d : I → ℝ → V3) (w u : ℝ → V3) (hc : edgeCurve e d w u)
    (hd : ∀ i, smooth (d i)) (hw : smooth w) (hu : smooth u)
    (hd0 : ∀ i, d i 0 = 0) (hw0 : w 0 = 0) :
    ∑ i, nodalForce e i ⬝ᵥ acc (d i) =
      2 * ∑ j, momentTerm e (fun i => deriv (d i) 0) (deriv w 0) j := by
  have he (j : T) := acceleration (P (e.l j)) _ _ _ _ (hd (e.l j)) (hd (e.r j)) hw hu
    (hd0 _) (hd0 _) hw0 (by rw [e.shared];exact (by simpa only [e.shared] using hc j))
  rw [discrete_parts e (fun i => acc (d i))]
  have hc0 := cancel e (acc w) (acc u)
  simp only [dotProduct_add,Finset.sum_add_distrib] at hc0
  simp only [he,dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,momentTerm,hc0,zero_add]
end OSG.Cloud
