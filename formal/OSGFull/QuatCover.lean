import OSGFull.QuatMap
import OSGFull.PackingJoint
open Matrix ObsGeom OSG.Packing
noncomputable section
namespace OSG.Quat

def sign (i : Fin 4) : V3 :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] i
def D (i : Fin 4) : M3 := diagonal (sign i)
def turn (i : Fin 4) (q : Q4) : Q4 :=
  ![q, ![-q 1,q 0,-q 3,q 2], ![-q 2,q 3,q 0,-q 1], ![-q 3,-q 2,q 1,q 0]] i

theorem half_turn (i : Fin 4) : (D i)ᵀ = D i ∧ D i * D i = 1 := by
  constructor
  · exact diagonal_transpose _
  · ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [D,sign]

set_option maxHeartbeats 2000000 in
theorem action (i : Fin 4) (q : Q4) :
    normSq (turn i q) = normSq q ∧ rotation (turn i q) = D i * rotation q := by
  constructor
  · fin_cases i <;> simp [turn,normSq,Fin.sum_univ_succ] <;> ring
  · ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [D,sign,turn,rotation,diagonal_mul] <;> ring

set_option maxHeartbeats 1000000 in
theorem determinant_sum (R : M3) :
    (D 0*R+1).det+(D 1*R+1).det+(D 2*R+1).det+(D 3*R+1).det = 4+4*R.det := by
  simp [Matrix.det_fin_three,D,sign,diagonal_mul]
  ring

theorem cover (R : M3) (h : Proper R) : ∃ q : Q4, normSq q=1 ∧ rotation q=R := by
  have hx : ∃ i, IsUnit (D i*R+1).det := by
    by_contra! he
    have hz (i : Fin 4) : (D i*R+1).det = 0 := not_ne_iff.mp (fun hn => he i (isUnit_iff_ne_zero.mpr hn))
    have hh := determinant_sum R
    rw [hz,hz,hz,hz,h.2] at hh
    norm_num at hh
  obtain ⟨i,hi⟩ := hx
  obtain ⟨hs,hd⟩ := half_turn i
  have ho : (D i*R)ᵀ * (D i*R) = 1 := by
    rw [transpose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc (D i),hd,Matrix.one_mul,h.1]
  obtain ⟨q,hq,hr⟩ := in_chart _ ho hi
  obtain ⟨h1,h2⟩ := action i q
  exact ⟨turn i q,h1.trans hq,by rw [h2,hr,← Matrix.mul_assoc,hd,Matrix.one_mul]⟩

def atR (c : Atlas) (z : Vec) := rotation (atQ c z)

theorem smooth (c : Atlas) (i j : Fin 3) : ContDiff ℝ 2 (fun z => atR c z i j) := by
  have h := (atlas_smooth c).2
  fin_cases i <;> fin_cases j <;> simp [atR,rotation] <;> fun_prop

theorem unit_chart {n : ℕ} (c : Face n) (z : Fin n → ℝ) : normSq (direction c z) = 1 := by
  have hp : 0 < normSq (raw c z) := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c.1,Finset.mem_univ _,?_⟩
    simp [raw]
  unfold direction
  rw [normSq]
  simp only [div_pow,Real.sq_sqrt hp.le,← Finset.sum_div]
  exact div_self hp.ne'

theorem onto (t : V3) (R : M3) (ht : t ⬝ᵥ t = 1) (hr : Proper R) (a b : Bool) :
    ∃ c : Atlas, ∃ z ∈ cube, atT c z=t ∧ atR c z=R ∧ c.2.2=(a,b) := by
  obtain ⟨q,hq,he⟩ := cover R hr
  have hu : normSq t = 1 := by simpa only [normSq,pow_two,dotProduct] using ht
  obtain ⟨_,c,z,hz,h1,h2,h3⟩ := atlas_cover _ _ hu hq a b
  exact ⟨c,z,hz,h1,by rw [atR,h2,he],h3⟩

theorem range (c : Atlas) (z : Vec) : atT c z ⬝ᵥ atT c z = 1 ∧ Proper (atR c z) := by
  have h : normSq (atT c z) = 1 := unit_chart _ _
  exact ⟨by simpa only [normSq,pow_two,dotProduct] using h, proper _ (unit_chart _ _)⟩
end OSG.Quat
