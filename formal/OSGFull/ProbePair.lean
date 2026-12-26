import OSGFull.LocalAnalytic
import OSGFull.RingClosure
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Slot := Fin 3 × Fin 3
abbrev Rays := Fin 8 → V3 × V3
abbrev Depths := Fin 8 → ℝ

/-- In the first camera frame, the other center is t, and V maps
    displacement vectors into the other camera frame. -/
structure Fit (d : Rays) (V : M3) (t : V3) (u v : Depths) : Prop where
  proper : Proper V
  first : ∀ j, 0 < u j
  second : ∀ j, 0 < v j
  eqn : ∀ j, V *ᵥ (u j • (d j).1 - t) = v j • (d j).2

def row : Slot ≃ Option (Fin 8) := Fintype.equivOfCardEq (by simp [Slot])
def vector (M : M3) : Slot → ℝ := fun k => M k.1 k.2
def substRow : Slot → ℝ := fun i => if row i = none then 1 else 0

/-- Eight epipolar rows, completed by one coordinate to select a chart. -/
def system (d : Rays) (p : Slot) : Matrix Slot Slot ℝ :=
  Matrix.of fun i k => match row i with
    | none => if k = p then 1 else 0
    | some j => (d j).2 k.1 * (d j).1 k.2

def annihilates (d : Rays) (M : M3) := ∀ j, (d j).2 ⬝ᵥ (M *ᵥ (d j).1) = 0

def epi (d : Rays) (p : Slot) : M3 :=
  Matrix.of fun i j => (system d p).cramer substRow (i,j)

theorem apply_system (d : Rays) (p : Slot) (M : M3) (h : annihilates d M) :
    system d p *ᵥ vector M = vector M p • substRow := by
  funext i
  simp only [system,mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,substRow]
  cases row i with
  | none => simp
  | some j =>
    simp only [reduceCtorEq,if_false,mul_zero,Fintype.sum_prod_type,vector]
    simpa only [mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using h j

theorem cramer_identity (d : Rays) (p : Slot) (M : M3) (h : annihilates d M) :
    vector M p • epi d p = (system d p).det • M := by
  have he := congrArg (system d p).adjugate.mulVec (apply_system d p M h)
  rw [mulVec_mulVec,Matrix.adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul,
    ← Matrix.cramer_eq_adjugate_mulVec] at he
  ext i j
  exact (congrFun he (i,j)).symm

theorem pivot_ne {d : Rays} {p : Slot} (hd : (system d p).det ≠ 0)
    (M : M3) (h : annihilates d M) (hm : M ≠ 0) : vector M p ≠ 0 := by
  intro hz
  have he := cramer_identity d p M h
  rw [hz,zero_smul] at he
  exact hm ((smul_eq_zero.mp he.symm).resolve_left hd)

variable {d : Rays} {V : M3} {t : V3} {u v : Depths}

theorem physical_line (hf : Fit d V t u v) (w : V3)
    (ht : ∀ a, t ⬝ᵥ (w ⨯₃ a) = 0) : annihilates d (V * skew w) := by
  intro j
  apply mul_left_cancel₀ (hf.second j).ne'
  rw [mul_zero,← smul_eq_mul,← smul_dotProduct,← hf.eqn,← mulVec_mulVec,proper_dot hf.proper,
    spin,sub_dotProduct,smul_dotProduct,dot_cross_self,smul_zero,ht,sub_zero]

theorem line_ne (hv : Proper V) (ht : t ≠ 0) : V * skew t ≠ 0 := by
  intro hz
  have h : skew t = 0 := by
    rw [← Matrix.one_mul (skew t),← hv.1,Matrix.mul_assoc,hz,Matrix.mul_zero]
  have e (i j : Fin 3) := congrFun (congrFun h i) j
  apply ht
  funext k
  fin_cases k
  · exact e 2 1
  · exact e 0 2
  · exact e 1 0

theorem baseline_ne (hf : Fit d V t u v) {p : Slot} (hd : (system d p).det ≠ 0) : t ≠ 0 := by
  intro hz
  let w := axis3 p.2
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h p.2
    simp [w,axis3] at he
  have he := pivot_ne hd _ (physical_line hf w (by simp [hz])) (line_ne hf.proper hw)
  have hm : (V * skew w) *ᵥ w = 0 := by
    rw [← mulVec_mulVec,spin,cross_self,mulVec_zero]
  change (V * skew w) *ᵥ Pi.single p.2 1 = 0 at hm
  rw [mulVec_single_one] at hm
  exact he (congrFun hm p.1)

theorem physical_epi (hf : Fit d V t u v) {p : Slot} (hd : (system d p).det ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ epi d p = k • (V * skew t) := by
  have ha := physical_line hf t (dot_self_cross t)
  have hn := pivot_ne hd _ ha (line_ne hf.proper (baseline_ne hf hd))
  refine ⟨(vector (V * skew t) p)⁻¹ * (system d p).det,mul_ne_zero (inv_ne_zero hn) hd,?_⟩
  rw [← smul_smul,← cramer_identity d p _ ha,inv_smul_smul₀ hn]

end OSG.Probe
