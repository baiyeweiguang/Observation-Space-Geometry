import OSGFull.QuatTensor
import OSGFull.QuatCover
import OSGFull.TrialMap
open Matrix ObsGeom OSG.Packing OSG.Oblique
noncomputable section
namespace OSG.Quat

def rig (n t : V3) (R : M3) : Rig := ⟨n,R *ᵥ n,t,1,R⟩
def chart (n : V3) (c : Atlas) (z : Vec) := rig n (atT c z) (atR c z)
def nice (s : Vec → Rig) :=
  ContDiff ℝ 2 (fun z => (s z).n) ∧ ContDiff ℝ 2 (fun z => (s z).m) ∧
  ContDiff ℝ 2 (fun z => (s z).T) ∧ Patch.C (fun z => (s z).A) ∧ Patch.C (fun z => (s z).B)

theorem chart_nice (n : V3) (c : Atlas) : nice (chart n c) :=
  ⟨contDiff_const,(show Patch.C (atR c) from smooth c).mv contDiff_const,
    (atlas_smooth c).1,fun _ _ => contDiff_const,smooth c⟩

theorem nice.prior {s : Vec → Rig} (h : nice s) (d : Bool) :
    nice (fun z => prior (s z) d) := by
  cases d
  · exact h
  · exact ⟨h.2.1,h.1,h.2.2.1.neg,h.2.2.2.2,h.2.2.2.1⟩

theorem cross {a b : Vec → V3} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (fun z => a z ⨯₃ b z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

theorem dot {a b : Vec → V3} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (fun z => a z ⬝ᵥ b z) := by unfold dotProduct; fun_prop

theorem nice.basis {s : Vec → Rig} (h : nice s) (k : Bool) (i : I) :
    ContDiff ℝ 2 (fun z => basis (s z) k i) := by
  obtain ⟨hn,hm,ht,ha,hb⟩ := h
  have hl := cross hn hm
  have hy := dot hm ht
  cases i with
  | inl j =>
    fin_cases j
    · exact contDiff_const
    · exact dot hn ht
    · exact hy
    · exact dot hl ht
  | inr ij =>
    obtain ⟨j,i⟩ := ij
    have hs : ContDiff ℝ 2 (fun z => if k then y (obs (s z)) else 1) := by
      cases k
      · exact contDiff_const
      · exact hy
    apply hs.mul
    fin_cases j
    · exact contDiff_pi.mp (hb.tr.mv hn) i
    · exact contDiff_pi.mp (ha.tr.mv hm) i
    · exact contDiff_pi.mp (ha.tr.mv hl) i
    · exact contDiff_pi.mp (hb.tr.mv hl) i

theorem nice.weighted {s : Vec → Rig} (h : nice s) (c : Atlas) (d : Bool) :
    ContDiff ℝ 2 (fun z => weight c d (s z)) := by
  have hk := h.prior d
  unfold weight
  by_cases he : gate c d = true
  · simp only [he,if_true]
    exact (dot hk.2.1 hk.2.2.1).pow 2
  · simp only [if_neg he];exact contDiff_const

theorem smooth_kernel (n : V3) (c : Atlas) (i : Terms) :
    ContDiff ℝ 2 (fun z => kernel c (chart n c z) i) := by
  obtain ⟨⟨d,k⟩,i,j⟩ := i
  have h := chart_nice n c
  have hb := ((h.prior d).basis k i).mul ((h.prior d).basis k j)
  have hm : ContDiff ℝ 2 (fun z => if k then (1:ℝ) else weight c d (chart n c z)) := by
    cases k
    · exact h.weighted c d
    · exact contDiff_const
  exact (hm.mul (h.weighted c (!d))).mul hb

abbrev Bank := Atlas → Coef
def evaluate (n : V3) (u : Bank × Vec) := ∑ c, u.1 c ⬝ᵥ kernel c (chart n c u.2)
def inject (c : Atlas) (a : Coef) : Bank := fun j => if j=c then a else 0
theorem value (n : V3) (c : Atlas) (z : Vec) (a : Coef) :
    evaluate n (inject c a,z) = a ⬝ᵥ kernel c (chart n c z) := by
  unfold evaluate
  rw [Finset.sum_eq_single c]
  · simp [inject]
  · intro j _ hj
    simp [inject,hj]
  · simp

theorem smooth_eval (n : V3) : ContDiff ℝ 2 (evaluate n) := by
  have h (c : Atlas) (i : Terms) : ContDiff ℝ 2 (fun u : Bank × Vec => kernel c (chart n c u.2) i) :=
    (smooth_kernel n c i).comp contDiff_snd
  unfold evaluate dotProduct
  fun_prop
end OSG.Quat
