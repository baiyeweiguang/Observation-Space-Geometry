import OSGFull.QuatValues
import OSGFull.PackingJoint
open Matrix ObsGeom OSG.Packing OSG.Oblique Set
noncomputable section
namespace OSG.Quat
variable {Y σ d : ℝ} {s : Rig} {c : Atlas}
variable {ι : Type} [Fintype ι] [Nonempty ι]

def branches (p : ι → Pair) (d : ℝ) (c : Atlas) :=
  {a : ι → Bank | ∀ i, a i ∈ choices d (p i) c}

def jointScore (n : V3) (s : Rig) (d : ℝ) (u : Vec) (a : ι → Bank) :=
  component (evaluate n) a u / denominator (obs s) d

theorem joint_exact (hd : large Y σ d) (p : ι → Pair) (h : ∀ i, Valid (scene s (p i)) Y σ)
    (hm : matchTag s c d) (n : V3) (u : Vec) (hc : chart n c u = s) :
    ∃ m : ι → ℝ, (∀ i, IsGLB (values (scene s (p i))) (m i)) ∧
      IsLeast (jointScore n s d u '' branches p d c) (mean m) := by
  have hh (i : ι) : ∃ r, IsLeast (score n s d u '' choices d (p i) c) r ∧
      IsGLB (values (scene s (p i))) r := by
    rw [represented hd (h i) hm n u hc]
    exact minimum (h i) hd
  choose m hl hgl using hh
  have he (a : ι → Bank) : jointScore n s d u a = mean fun i => score n s d u (a i) := by
    unfold jointScore component score mean
    rw [← Finset.sum_div];ring
  refine ⟨m,hgl,?_,?_⟩
  · choose a ha hev using fun i => (hl i).1
    exact ⟨a,ha,by rw [he]; exact congrArg mean (funext hev)⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [he]
    exact mean_mono fun i => (hl i).2 ⟨_,ha i,rfl⟩

omit [Nonempty ι] in
theorem aggregate (p : ι → Pair) (a : ι → Bank) (ha : a ∈ branches p d c) :
    ∃ f : Coef, (∀ i, ∃ m, admitted c m ∧ ∃ z ∈ box d m,
      inject c (encoded (p i) m z) = a i) ∧ ∀ n u,
      component (evaluate n) a u = f ⬝ᵥ kernel c (chart n c u) := by
  obtain ⟨f,hf⟩ := mean_expansion (fun i => a i c)
  refine ⟨f,ha,fun n u => ?_⟩
  rw [← hf]
  unfold component
  apply congrArg mean
  funext i
  obtain ⟨m,_,z,_,he⟩ := ha i
  rw [← he,value]
  simp [inject]
end OSG.Quat
