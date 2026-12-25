import ObsGeom.FrameCone

/-! A nullspace of dimension three, split into 3 by 3 camera blocks.
"basis" is the exact common-column-space hypothesis. No restriction on I. -/
noncomputable section
namespace ObsGeom
open Matrix
variable {I : Type*}

def equalMetrics (V : I → M3) (r : I) : Prop :=
  (V r).det ≠ 0 ∧ ∀ i, (V i)ᵀ * V i = (V r)ᵀ * V r ∧ (V i).det = (V r).det

theorem metric_decode (V : I → M3) (r : I) (h : equalMetrics V r) :
    ∀ i, Proper (V i * (V r)⁻¹) := by
  intro i
  have u : IsUnit (V r).det := isUnit_iff_ne_zero.mpr h.1
  constructor
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V i)ᵀ,(h.2 i).1,
      Matrix.mul_assoc (V r)ᵀ, Matrix.mul_nonsing_inv _ u, Matrix.mul_one,
      ← transpose_mul, Matrix.mul_nonsing_inv _ u, transpose_one]
  · rw [det_mul,(h.2 i).2,mul_comm]
    exact (V r).det_nonsing_inv_mul_det u

theorem metric_necessary (V : I → M3) (r : I) (T : M3)
    (h : ∀ i, Proper (V i * T)) : equalMetrics V r := by
  have e (i) : (V i).det * T.det = 1 := by rw [← det_mul]; exact (h i).2
  have ht : T.det ≠ 0 := by
    intro he
    have hd := e r
    rw [he,mul_zero] at hd
    exact zero_ne_one hd
  have u : IsUnit T.det := isUnit_iff_ne_zero.mpr ht
  have hm (i) : (V i)ᵀ * V i = (T⁻¹)ᵀ * T⁻¹ := by
    calc
      (V i)ᵀ * V i = ((V i * T) * T⁻¹)ᵀ * ((V i * T) * T⁻¹) := by
        rw [Matrix.mul_assoc (V i),T.mul_nonsing_inv u,Matrix.mul_one]
      _ = _ := by
        rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V i * T)ᵀ,
            (h i).1,Matrix.one_mul]
  constructor
  · intro h0
    have hd := e r
    rw [h0,zero_mul] at hd
    exact zero_ne_one hd
  · exact fun i => ⟨(hm i).trans (hm r).symm,mul_right_cancel₀ ht ((e i).trans (e r).symm)⟩

theorem rotation_nullspace_iff (valid : (I → M3) → Prop) (V : I → M3) (r : I)
    (basis : ∀ U, valid U ↔ ∃ T : M3, ∀ i, U i = V i * T) :
    (∃ U, valid U ∧ ∀ i, Proper (U i)) ↔ equalMetrics V r := by
  constructor
  · rintro ⟨U,hu,hp⟩
    obtain ⟨T,ht⟩ := (basis _).mp hu
    exact metric_necessary V r T (fun i => by rw [← ht i]; exact hp i)
  · intro h
    exact ⟨fun i => V i * (V r)⁻¹,(basis _).mpr ⟨(V r)⁻¹,fun _ => rfl⟩,metric_decode V r h⟩
end ObsGeom
