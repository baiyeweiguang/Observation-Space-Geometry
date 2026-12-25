import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative chart updates

Abstract model statements and exact scalar identities used in the note.
The equivalence and linearization hypotheses belong to the caller.
-/
namespace Scale
noncomputable section

def Minimizes {α : Type} (Q : α → ℝ) (x : α) : Prop :=
  ∀ y, Q x ≤ Q y

theorem transport {U V : Type} (Q : U → ℝ) (T : V ≃ U) (v : V) :
    Minimizes (fun z => Q (T z)) v ↔ Minimizes Q (T v) := by
  constructor
  · intro h u
    obtain ⟨w, hw⟩ := T.surjective u
    rw [← hw]
    exact h w
  · intro h w
    exact h (T w)

theorem sameStep {U V : Type} (Q : U → ℝ) (T : V ≃ U) (v : V) (u : U)
    (h : Minimizes (fun z => Q (T z)) v)
    (hu : ∀ w, Minimizes Q w → w = u) : T v = u :=
  hu _ ((transport Q T v).mp h)

theorem dampedTransport {U V : Type} (Q M : U → ℝ) (μ : ℝ) (T : V ≃ U) (v : V) :
    Minimizes (fun z => Q (T z) + μ * M (T z)) v ↔
    Minimizes (fun w => Q w + μ * M w) (T v) :=
  transport (fun w => Q w + μ * M w) T v

theorem ratioLinear (l m dl dm : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) :
    (m/l) * (dm/m - dl/l) = (dm*l - m*dl) / l^2 := by
  field_simp

theorem ratioTransport (l m dl dm : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) :
    dl*(m/l) + l*((m/l)*(dm/m - dl/l)) = dm := by
  field_simp
  ring

theorem normalizedPoint (X Z dX dZ : ℝ) (hz : Z ≠ 0) :
    dZ*(X/Z) + Z*((dX - X/Z*dZ)/Z) = dX := by
  field_simp
  ring

theorem depthError (h z dh dz t : ℝ) (hd : h+t*dh ≠ 0) :
    (h*z + t*(dh*z+h*dz))/(h+t*dh) - (z+t*dz)
      = -(t^2*dh*dz)/(h+t*dh) := by
  field_simp
  ring

theorem inverseError (z dz t : ℝ) (hz : z ≠ 0) (hd : z - t*dz ≠ 0) :
    1 / (1/z - t*dz/z^2) - (z+t*dz) = (t*dz)^2 / (z - t*dz) := by
  have h : 1/z - t*dz/z^2 = (z-t*dz)/z^2 := by field_simp
  rw [h, one_div, inv_div]
  field_simp
  ring

theorem energyBounds {ι : Type} (I : Finset ι) (q d : ι → ℝ) (a b : ℝ)
    (h : ∀ i ∈ I, a*d i ≤ q i ∧ q i ≤ b*d i) :
    a*(∑ i ∈ I, d i) ≤ ∑ i ∈ I, q i ∧ (∑ i ∈ I, q i) ≤ b*(∑ i ∈ I, d i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),
    Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

theorem normalizedEnergy {ι : Type} (I : Finset ι) (q d : ι → ℝ) (a b : ℝ)
    (h : ∀ i ∈ I, a*d i ≤ q i ∧ q i ≤ b*d i) (hd : 0 < ∑ i ∈ I, d i) :
    a ≤ (∑ i ∈ I, q i) / (∑ i ∈ I, d i) ∧
      (∑ i ∈ I, q i) / (∑ i ∈ I, d i) ≤ b := by
  have t := energyBounds I q d a b h
  exact ⟨(le_div_iff₀ hd).mpr t.1, (div_le_iff₀ hd).mpr t.2⟩

theorem costInterval (k : ℕ) (hk : 2 ≤ k) :
    6*(k-1)-1 + 7 = 6*k := by omega

end
end Scale
