import OSGFull.Harmonics
open Matrix ObsGeom Set OSG.Rays
noncomputable section
namespace OSG.Harmonics
abbrev small := space (tensor firstT firstR)

theorem constant_mem {ι : Type} (φ : ι → Fn) (i : ι) (hi : φ i = 1)
    (x : ℝ) : (fun _ : Pose => x) ∈ space φ := by
  have h := (space φ).smul_mem x (basis_mem φ i)
  rw [hi] at h
  convert h using 1
  funext z
  simp

theorem linear_rotation (u : V3) (i : I) :
    (fun z : Pose => (z.R *ᵥ u) i) ∈ space firstR := by
  have h : (fun z : Pose => (z.R *ᵥ u) i) = ∑ j, u j • rot i j := by
    funext z
    simp [mulVec, dotProduct, rot, Finset.sum_apply, mul_comm]
  rw [h]
  exact (space firstR).sum_mem fun j _ =>
    (space firstR).smul_mem _ (basis_mem firstR (some (i,j)))

theorem cross_rotation (n u : V3) (i : I) :
    (fun z : Pose => (n ⨯₃ (z.R *ᵥ u)) i) ∈ space firstR := by
  have h (a b : I) := (space firstR).sub_mem
    ((space firstR).smul_mem (n a) (linear_rotation u b))
    ((space firstR).smul_mem (n b) (linear_rotation u a))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem mixed (u v : Pose → V3) (hu : ∀ i, (fun z => u z i) ∈ space firstR)
    (hv : ∀ i, (fun z => v z i) ∈ space firstT) :
    (fun z => u z ⬝ᵥ v z) ∈ small := by
  have h : (fun z => u z ⬝ᵥ v z) =
      ∑ i, (fun z => v z i) * (fun z => u z i) := by
    funext z
    simp [Finset.sum_apply,dotProduct,mul_comm]
  rw [h]
  exact small.sum_mem fun i _ =>
    bilinear _ _ _ (fun j k => basis_mem (tensor firstT firstR) (j,k)) (hv i) (hu i)

theorem fixed (u v : V3) : (fun z : Pose => u ⬝ᵥ (z.R *ᵥ v)) ∈ small := by
  simp_rw [dotProduct_comm u]
  exact mixed (fun z => z.R *ᵥ v) (fun _ => u) (linear_rotation v)
    (fun i => constant_mem firstT none rfl (u i))

def E (P Q : V3) (r l : ℝ) (z : Pose) := l • z.t - r • P + z.R *ᵥ Q

theorem field_mem (P Q : V3) (r l : ℝ) (u : Pose → V3)
    (hu : ∀ i, (fun z => u z i) ∈ space firstR)
    (hq : (fun z => u z ⬝ᵥ (z.R *ᵥ Q)) ∈ small) :
    (fun z => u z ⬝ᵥ E P Q r l z) ∈ small := by
  have h := small.add_mem (small.sub_mem
    (small.smul_mem l (mixed u Pose.t hu (fun i => basis_mem firstT (some i))))
    (small.smul_mem r (mixed u (fun _ => P) hu
      (fun i => constant_mem firstT none rfl (P i))))) hq
  convert h using 1
  funext z
  simp [E,dotProduct_add,dotProduct_sub,dotProduct_smul]

theorem expansion (n P Q : V3) (r l : ℝ) :
    ∃ c : TIdx × RIdx → ℝ, ∀ z : Pose,
    numerator n (z.R *ᵥ n) (E P Q r l z) r =
      ∑ i, c i * (trFeat i.1 z * roFeat i.2 z) := by
  have hn := field_mem P Q r l (fun _ => n)
    (fun i => constant_mem firstR none rfl (n i)) (fixed n Q)
  have hm := field_mem P Q r l (fun z => z.R *ᵥ n) (linear_rotation n) (by
    simp_rw [fun z : Pose => proper_dot z.so n Q]
    exact constant_mem (tensor firstT firstR) (none,none) (by
      change (1:Fn)*1 = 1
      rw [one_mul]) _)
  have he := field_mem P Q r l (fun z => n ⨯₃ (z.R *ᵥ n)) (cross_rotation n n) (by
    convert fixed n (n ⨯₃ Q) using 1
    funext z
    rw [dotProduct_comm, triple_product_permutation, ro_cross_transport z.so])
  let W := space (tensor trFeat roFeat)
  have hw := W.add_mem (W.add_mem (tensor_square hn)
    (W.smul_mem ((r^2)⁻¹) (tensor_square hm)))
    (W.smul_mem ((1+r^2)⁻¹) (tensor_square he))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  refine ⟨c,fun z => ?_⟩
  simpa only [numerator, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply,Pi.mul_apply,Pi.pow_apply,div_eq_inv_mul] using (congrFun hc z).symm

theorem branch_expansion (n P Q : V3) (r l : ℝ) (hn : n ⬝ᵥ n = 1) (hr : 0 < r) :
    Fintype.card (TIdx × RIdx) = 315 ∧
    ∃ c : TIdx × RIdx → ℝ, ∀ z : Pose, 0 < area n (z.R *ᵥ n) →
    ∃ U V, feasible n (z.R *ᵥ n) (E P Q r l z) r U V ∧
      (∀ u v, feasible n (z.R *ᵥ n) (E P Q r l z) r u v → energy U V ≤ energy u v) ∧
      area n (z.R *ᵥ n) * energy U V = ∑ i, c i * (trFeat i.1 z * roFeat i.2 z) := by
  obtain ⟨c,hc⟩ := expansion n P Q r l
  refine ⟨by simp [TIdx,RIdx,I,D],c,fun z h => ?_⟩
  obtain ⟨U,V,hf,he,ho⟩ := optimal _ _ (E P Q r l z) r hn
    ((proper_dot z.so n n).trans hn) hr h
  exact ⟨U,V,hf,ho,he.trans (hc z)⟩
end OSG.Harmonics
