import OSGFull.ProbePair
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def len (x : V3) := Real.sqrt (x ⬝ᵥ x)
def dir (x : V3) := (len x)⁻¹ • x

theorem len_pos {x : V3} (hx : x ≠ 0) : 0 < len x :=
  Real.sqrt_pos.mpr (dot_nonzero3 _ hx)

theorem len_smul (x : V3) {u : ℝ} (hu : 0 < u) : len (u • x) = u * len x := by
  rw [len,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self hu.le,len]

theorem dir_smul (x : V3) {u : ℝ} (hu : 0 < u) : dir (u • x) = dir x := by
  rw [dir,len_smul _ hu,smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hu.ne',mul_one,dir]

theorem dir_rot {V : M3} (hv : Proper V) (x : V3) : dir (V *ᵥ x) = V *ᵥ dir x := by
  simp only [dir,len,proper_dot hv,mulVec_smul]

/-- Project perpendicular to the baseline using the essential matrix.
    Both projectors have the same unknown scale. -/
def leftRay (d : Rays) (p : Slot) (j : Fin 8) :=
  ((epi d p)ᵀ * epi d p) *ᵥ (d j).1
def rightRay (d : Rays) (p : Slot) (j : Fin 8) :=
  (epi d p * (epi d p)ᵀ) *ᵥ (d j).2

variable {d : Rays} {p : Slot} {V : M3} {t : V3} {u v : Depths}

theorem intertwine (hv : Proper V) (t : V3) (k : ℝ) :
    let M := k • (V * skew t)
    (M * Mᵀ) * V = V * (Mᵀ * M) := by
  simp only [transpose_smul,transpose_mul,skew_transpose,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,hv.1,Matrix.one_mul,Matrix.mul_one,smul_neg,
    ← Matrix.mul_assoc Vᵀ V]

theorem transverse (hf : Fit d V t u v) (hd : (system d p).det ≠ 0) (j : Fin 8) :
    u j • (V *ᵥ leftRay d p j) = v j • rightRay d p j := by
  obtain ⟨k,_,hk⟩ := physical_epi hf hd
  have he : (epi d p * (epi d p)ᵀ) * V = V * ((epi d p)ᵀ * epi d p) := by
    rw [hk]
    exact intertwine hf.proper t k
  have ht : epi d p *ᵥ t = 0 := by
    rw [hk,smul_mulVec,← mulVec_mulVec,spin,cross_self,mulVec_zero,smul_zero]
  have h := congrArg (fun w => (epi d p * (epi d p)ᵀ) *ᵥ w) (hf.eqn j)
  dsimp only at h
  rw [mulVec_mulVec,he,← mulVec_mulVec,mulVec_sub,mulVec_smul,
      ← mulVec_mulVec (M := (epi d p)ᵀ) (N := epi d p) (v := t),ht,mulVec_zero,sub_zero,
      mulVec_smul,mulVec_smul] at h
  exact h

def source (d : Rays) (p : Slot) (i j : Fin 8) :=
  frame (dir (leftRay d p i)) (dir (leftRay d p j))
def target (d : Rays) (p : Slot) (i j : Fin 8) :=
  frame (dir (rightRay d p i)) (dir (rightRay d p j))
def orient (d : Rays) (p : Slot) (i j : Fin 8) :=
  ((source d p i j)⁻¹ * target d p i j)ᵀ

theorem transport_dir (hf : Fit d V t u v) (hd : (system d p).det ≠ 0) (i : Fin 8) :
    dir (rightRay d p i) = V *ᵥ dir (leftRay d p i) := by
  rw [← dir_smul _ (hf.second i),← transverse hf hd,dir_smul _ (hf.first i),dir_rot hf.proper]

theorem orient_eq (hf : Fit d V t u v) (hd : (system d p).det ≠ 0)
    {i j : Fin 8} (ha : (source d p i j).det ≠ 0) :
    orient d p i j = V := by
  have e : target d p i j = source d p i j * Vᵀ := by
    rw [target,transport_dir hf hd,transport_dir hf hd,source]
    let x := dir (leftRay d p i)
    let y := dir (leftRay d p j)
    ext r c
    change frame (V *ᵥ x) (V *ᵥ y) r c = (frame x y r ᵥ* Vᵀ) c
    rw [vecMul_transpose]
    fin_cases r
    · rfl
    · rfl
    · exact congrFun (ro_cross_transport hf.proper _ _) c
  rw [orient,e,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ha),
    transpose_transpose]

end OSG.Probe
