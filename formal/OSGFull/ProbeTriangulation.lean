import OSGFull.ProbeOrientation
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {d : Rays} {p : Slot} {V : M3} {t : V3} {u v : Depths}

theorem transverse_norm (hf : Fit d V t u v) (hd : (system d p).det ≠ 0) (j : Fin 8) :
    u j * len (leftRay d p j) = v j * len (rightRay d p j) := by
  have h := congrArg len (transverse hf hd j)
  rw [len_smul _ (hf.first j),len_smul _ (hf.second j)] at h
  simpa only [len,proper_dot hf.proper] using h

theorem transverse_right (hf : Fit d V t u v) (hd : (system d p).det ≠ 0)
    (j : Fin 8) (hl : leftRay d p j ≠ 0) : rightRay d p j ≠ 0 := by
  intro hz
  have h := transverse_norm hf hd j
  have e : len 0 = 0 := by simp [len]
  rw [hz,e,mul_zero] at h
  exact (mul_pos (hf.first j) (len_pos hl)).ne' h

def delta (d : Rays) (p : Slot) (V : M3) (j : Fin 8) :=
  len (rightRay d p j) • (d j).1 - len (leftRay d p j) • (Vᵀ *ᵥ (d j).2)

theorem delta_eq (hf : Fit d V t u v) (hd : (system d p).det ≠ 0) (j : Fin 8) :
    u j • delta d p V j = len (rightRay d p j) • t := by
  have h := congrArg (fun w => Vᵀ *ᵥ w) (hf.eqn j)
  dsimp only at h
  rw [mulVec_mulVec,hf.proper.1,one_mulVec,mulVec_smul] at h
  rw [delta,smul_sub,smul_smul,smul_smul,transverse_norm hf hd j,mul_comm (u j),
    mul_comm (v j),← smul_smul,← smul_smul,← h,← smul_sub,sub_sub_cancel]

theorem delta_ne (hf : Fit d V t u v) (hd : (system d p).det ≠ 0)
    (j : Fin 8) (hl : leftRay d p j ≠ 0) : delta d p V j ≠ 0 := by
  intro hz
  have h := delta_eq hf hd j
  rw [hz,smul_zero] at h
  exact baseline_ne hf hd ((smul_eq_zero.mp h.symm).resolve_left
    (len_pos (transverse_right hf hd j hl)).ne')

theorem direction_eq (hf : Fit d V t u v) (hd : (system d p).det ≠ 0)
    (j : Fin 8) (hl : leftRay d p j ≠ 0) : dir (delta d p V j) = dir t := by
  rw [← dir_smul _ (hf.first j),delta_eq hf hd,dir_smul _ (len_pos (transverse_right hf hd j hl))]

theorem depths_eq (hf : Fit d V t u v) (hd : (system d p).det ≠ 0)
    (j : Fin 8) (hl : leftRay d p j ≠ 0) :
    len (rightRay d p j) / len (delta d p V j) = u j / len t ∧
    len (leftRay d p j) / len (delta d p V j) = v j / len t := by
  have hn := len_pos (transverse_right hf hd j hl)
  have ht := len_pos (baseline_ne hf hd)
  have hz := len_pos (delta_ne hf hd j hl)
  have h := congrArg len (delta_eq hf hd j)
  rw [len_smul _ (hf.first j),len_smul _ hn] at h
  rw [div_eq_div_iff hz.ne' ht.ne',div_eq_div_iff hz.ne' ht.ne']
  refine ⟨h.symm,?_⟩
  apply mul_left_cancel₀ (hf.first j).ne'
  rw [← mul_assoc,transverse_norm hf hd j,mul_assoc,← h,mul_left_comm]

end OSG.Probe
