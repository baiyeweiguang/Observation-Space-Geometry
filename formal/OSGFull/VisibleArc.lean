import OSGFull.LocalTemplate
import OSGFull.QuatCover
noncomputable section
open OSG.Four OSG.LocalFamily Matrix Set Filter ObsGeom OSG.Packing OSG.Quat
open scoped ContDiff Topology
namespace OSG.Visible

theorem raise_depth (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1)) (h₀ : 0 < f 0) (h₁ : 0 < f 1) :
    ∃ c : ℝ, ∀ d ≥ c, ∀ t ∈ Icc (0:ℝ) 1, 0 < f t + d*(t*(1-t)) := by
  let K := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ f t ≤ 0}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hc continuousOn_const) (fun _ ht => ht.1)
  have hp (t : ℝ) (ht : t ∈ K) : 0 < t*(1-t) := by
    exact mul_pos (lt_of_le_of_ne ht.1.1 (by rintro rfl; exact h₀.not_ge ht.2))
      (sub_pos.mpr (lt_of_le_of_ne ht.1.2 (by rintro rfl; exact h₁.not_ge ht.2)))
  have h : ContinuousOn (fun t => -f t / (t*(1-t))) K :=
    (hc.neg.mono (fun _ ht => ht.1)).div (by fun_prop) fun t ht => (hp t ht).ne'
  obtain ⟨c,hu⟩ := hk.bddAbove_image h
  refine ⟨max c 0 + 1,fun d hd t ht => ?_⟩
  rcases lt_or_ge 0 (f t) with hpos|hn
  · exact add_pos_of_pos_of_nonneg hpos
      (mul_nonneg (by linarith [le_max_right c 0]) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
  have hs : t ∈ K := ⟨ht,hn⟩
  have he : -f t / (t*(1-t)) ≤ c := hu ⟨t,hs,rfl⟩
  have hl := (div_lt_iff₀ (hp t hs)).mp (he.trans_lt (by linarith [le_max_left c 0] : c < d))
  linarith

def mix (q : Q4) (t : ℝ) : Q4 := (1-t) • q + t • OSG.Quat.seed 0
def bridge (q : Q4) (t : ℝ) : M3 := (normSq (mix q t))⁻¹ • rotation (mix q t)

theorem hemisphere {W : M3} (hw : Proper W) : ∃ q, normSq q = 1 ∧ 0 ≤ q 0 ∧ rotation q = W := by
  obtain ⟨q,hq,eq⟩ := cover W hw
  rcases le_total 0 (q 0) with h|h
  · exact ⟨q,hq,h,eq⟩
  refine ⟨(-1:ℝ) • q,?_,by simpa using h,?_⟩
  · simpa [normSq] using hq
  · rw [homogeneous,eq];simp

theorem positive {q : Q4} (hq : normSq q = 1) (hs : 0 ≤ q 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < normSq (mix q t) := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he];simp [mix,hq]
  have h : 0 < mix q t 0 := by
    simp [mix,OSG.Quat.seed]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hs) he
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨0,Finset.mem_univ _,pow_pos h _⟩

theorem path {W : M3} (hw : Proper W) :
    ∃ f : ℝ → Fin 3 → V3, Matrix.of (f 0) = W ∧ Matrix.of (f 1) = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, Proper (Matrix.of (f t)) ∧ ContDiffAt ℝ ω f t := by
  obtain ⟨q,hq,hs,hW⟩ := hemisphere hw
  refine ⟨fun t i j => bridge q t i j,?_,?_,fun t ht => ?_⟩
  · change bridge q 0 = W
    simp [bridge,mix,hq,hW]
  · change bridge q 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bridge,mix,OSG.Quat.seed,rotation,normSq,Fin.sum_univ_succ]
    all_goals simp only [show (![1,0,0,0] : Q4) 2 = 0 from rfl, show (![1,0,0,0] : Q4) 3 = 0 from rfl] <;> norm_num
  have hn := positive hq hs ht
  constructor
  · change Proper (bridge q t)
    obtain ⟨u,hu,he⟩ := normalize (mix q t) hn
    rw [bridge,he,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
    exact proper u hu
  · have hd : ContDiffAt ℝ ω (fun t => normSq (mix q t)) t := by
      simp only [normSq,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold bridge
    simp only [Matrix.smul_apply,smul_eq_mul]
    apply (hd.inv hn.ne').mul
    fin_cases i <;> fin_cases j <;> simp [rotation,mix] <;> fun_prop

end OSG.Visible
