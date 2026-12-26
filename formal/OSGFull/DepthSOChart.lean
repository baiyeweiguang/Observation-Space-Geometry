import OSGFull.DepthSOQuat
open Matrix
noncomputable section
namespace OSG.DepthRing
variable {B : Type} [CommRing B]

def flips (i : Fin 4) : Fin 3 → B :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] i
def half (i : Fin 4) : Mat3 B := diagonal (flips i)
def twist (i : Fin 4) (q : Spin B) : Spin B :=
  ![q,![-q 1,q 0,-q 3,q 2],![-q 2,q 3,q 0,-q 1],![-q 3,-q 2,q 1,q 0]] i

theorem half_spec (i : Fin 4) : (half i : Mat3 B)ᵀ = half i ∧
    (half i : Mat3 B) * half i = 1 ∧ (half i : Mat3 B).det = 1 := by
  refine ⟨diagonal_transpose _,?_,?_⟩
  · ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [half,flips]
  · fin_cases i <;> simp [half,flips,det_diagonal,Fin.prod_univ_succ]

set_option maxHeartbeats 2200000 in
theorem twist_identity (i : Fin 4) (q : Spin B) :
    sq (twist i q) = sq q ∧ form (twist i q) = half i * form q := by
  constructor
  · fin_cases i <;> simp [twist,sq] <;> ring
  · ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [half,flips,twist,form,diagonal_mul] <;> ring

theorem pivot_sum (R : Mat3 B) :
    4*pivot (half 0*R) + 4*pivot (half 1*R) + 4*pivot (half 2*R) + 4*pivot (half 3*R) = 16 := by
  simp [pivot,half,flips,diagonal_mul]
  ring

/-- The four principal open charts cover every prime of every real
algebra. The identity is valid in the original ring before localization. -/
theorem spin_chart [Algebra ℝ B] (R : Mat3 B) (ho : Rᵀ*R=1) (hd : R.det=1)
    (P : Ideal B) (hp : P.IsPrime) :
    ∃ q : Spin B, form q = sq q • R ∧ sq q ∉ P := by
  have h : ∃ i : Fin 4, 4*pivot (half i*R) ∉ P := by
    by_contra! hn
    have hh := P.add_mem (P.add_mem (P.add_mem (hn 0) (hn 1)) (hn 2)) (hn 3)
    rw [pivot_sum] at hh
    have hu : IsUnit (16:B) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (16:ℝ) ≠ 0)).map (algebraMap ℝ B)
    exact hp.ne_top (P.eq_top_of_isUnit_mem hh hu)
  obtain ⟨i,hi⟩ := h
  obtain ⟨ht,hm,hd'⟩ := half_spec (B := B) i
  have he : (half i * R)ᵀ * (half i * R) = 1 := by
    rw [transpose_mul,ht,Matrix.mul_assoc,← Matrix.mul_assoc (half i),hm,Matrix.one_mul,ho]
  have hf : (half i * R).det=1 := by rw [det_mul,hd',hd,one_mul]
  obtain ⟨hx,hy⟩ := spin_identity _ he hf
  obtain ⟨hz,hw⟩ := twist_identity i (spin (half i*R))
  refine ⟨twist i (spin (half i*R)),?_,by rw [hz,hx];exact hi⟩
  rw [hw,hz,hx,hy,Matrix.mul_smul,← Matrix.mul_assoc,hm,Matrix.one_mul]

end OSG.DepthRing
