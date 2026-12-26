import OSGFull.PackingSupport
open ObsGeom Set
noncomputable section
namespace OSG.Packing
variable {A I : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype I] [Nonempty I]

def mean (g : I → ℝ) := (∑ i, g i)/(Fintype.card I)
def component (f : A × Vec → ℝ) (a : I → A) (x : Vec) := mean fun i => f (a i,x)
def averageSlope (f : A × Vec → ℝ) (a : I → A) (x : Vec) : Vec :=
  fun j => mean fun i => slope f (a i) x j

theorem mean_mono {g h : I → ℝ} (hg : ∀ i, g i ≤ h i) : mean g ≤ mean h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hg i) (by positivity)

theorem mean_const (c : ℝ) : mean (I := I) (fun _ => c) = c := by
  have h : 0 < (Fintype.card I : ℝ) := by positivity
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne']

omit [Nonempty I] in
theorem mean_add (g h : I → ℝ) : mean (fun i => g i+h i) = mean g + mean h := by
  rw [mean,Finset.sum_add_distrib,add_div];rfl

omit [Nonempty I] in
theorem mean_dot (f : A × Vec → ℝ) (a : I → A) (x v : Vec) :
    mean (fun i => saEval (slope f (a i) x) v) = saEval (averageSlope f a x) v := by
  simp only [mean,saEval,averageSlope]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  ring

theorem joint (f : A × Vec → ℝ) (T : Set A) (hc : IsCompact T)
    (hf : ∀ a ∈ T, ∀ x ∈ cube, ContDiffAt ℝ 2 f (a,x)) :
    ∃ G C : ℝ, 0 ≤ G ∧ 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : ι → A),
      (∀ i, a i ∈ T) → ∀ x ∈ cube, (∀ j, |averageSlope f a x j| ≤ G) ∧ ∀ y ∈ cube,
      component f a y ≤ component f a x + saEval (averageSlope f a x) (y-x) + C*sq (y-x) := by
  obtain ⟨G,C,hg,hc',hb⟩ := support f T hc hf
  refine ⟨G,C,hg,hc',fun ι _ _ a ha x hx => ⟨fun j => ?_,fun y hy => ?_⟩⟩
  · have h (i : ι) := abs_le.mp ((hb _ (ha i) x hx).1 j)
    exact abs_le.mpr ⟨(mean_const (I := ι) (-G)).symm.le.trans (mean_mono fun i => (h i).1),
      (mean_mono fun i => (h i).2).trans (mean_const G).le⟩
  · have hh := mean_mono fun i => (hb _ (ha i) x hx).2 y hy
    rw [mean_add,mean_add,mean_dot,mean_const] at hh
    exact hh

end OSG.Packing
