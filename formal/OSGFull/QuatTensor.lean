import OSGFull.QuatFeature
import OSGFull.PackingMean
open Matrix ObsGeom OSG.Packing OSG.Oblique
noncomputable section
namespace OSG.Quat
abbrev Mode := Bool × Bool
abbrev Terms := Mode × I × I
abbrev Coef := Terms → ℝ
def kernel (c : Atlas) (s : Rig) (a : Terms) :=
  multiplier c a.1.1 a.1.2 s *
    (basis (prior s a.1.1) a.1.2 a.2.1 * basis (prior s a.1.1) a.1.2 a.2.2)
def encoded (p : Pair) (m : Mode) (z : ℝ × ℝ) : Coef :=
  let u := forms m.2 (points p m.1) z
  fun a => if a.1 = m then (u 0 a.2.1*u 0 a.2.2+u 1 a.2.1*u 1 a.2.2+
    u 2 a.2.1*u 2 a.2.2/(1+z.1^2)) else 0

theorem quadratic (w b : W) (L : ℝ) :
    (∑ i, ∑ j, w i * w j * (L*(b i*b j))) = L*(w ⬝ᵥ b)^2 := by
  unfold dotProduct
  rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem feature_count : Fintype.card Terms = 1024 ∧ Fintype.card Terms ≤ 8085 := by
  simp [Terms,Mode,I]

theorem encode (c : Atlas) (s : Rig) (p : Pair) (m : Mode) (z : ℝ × ℝ) :
    encoded p m z ⬝ᵥ kernel c s = multiplier c m.1 m.2 s *
      num (scene (prior s m.1) (points p m.1)) m.2 z := by
  let b := basis (prior s m.1) m.2
  let u := forms m.2 (points p m.1) z
  let L := multiplier c m.1 m.2 s
  have e : encoded p m z ⬝ᵥ kernel c s =
      ∑ i, ∑ j, (u 0 i * u 0 j + u 1 i * u 1 j + u 2 i * u 2 j / (1+z.1^2))*(L*(b i*b j)) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type]
      simp [encoded,kernel,u,L,b]
    · intro a _ h
      simp [encoded,h]
    · simp
  rw [e]
  simp only [add_mul,div_mul_eq_mul_div,Finset.sum_add_distrib,← Finset.sum_div,quadratic]
  rw [← formula]
  dsimp only [u,L,b]
  ring

theorem mean_expansion {ι : Type} [Fintype ι] (f : ι → Coef) :
    ∃ a : Coef, ∀ c s, mean (fun i => f i ⬝ᵥ kernel c s) = a ⬝ᵥ kernel c s := by
  refine ⟨fun j => mean fun i => f i j,fun c s => ?_⟩
  simp only [mean,dotProduct]
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul];ring
end OSG.Quat
