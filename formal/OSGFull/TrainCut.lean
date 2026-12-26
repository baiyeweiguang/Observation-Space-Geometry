import OSGFull.TrainBase
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


theorem winner [Fintype J] [Nonempty J] {A : Type*} (f : J → A → ℝ) :
    ∃ w : A → J, ∀ x j, f (w x) x ≤ f j x := by
  have h : ∀ x, ∃ i, ∀ j, f i x ≤ f j x := by
    intro x
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => f i x)
      Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose w hw using h
  exact ⟨w,hw⟩

def Decomposed (K : Pose I → ℝ) (S : Boxes I) (s : Finset I)
    (f g : J → Pose I → ℝ) (α β : ℝ) : Prop :=
  (∀ j (x y : Pose I), (∀ i ∈ s, x i = y i) → f j x = f j y) ∧
  (∀ j (x y : Pose I), (∀ i ∉ s, x i = y i) → g j x = g j y) ∧
  ∀ x ∈ box S, (∀ j, K x - α ≤ f j x + g j x) ∧
    ∃ j, f j x + g j x ≤ K x + β

theorem to_cut [Fintype J] [Nonempty J] {K : Pose I → ℝ} {S : Boxes I} {s : Finset I}
    {f g : J → Pose I → ℝ} {α β : ℝ} (h : Decomposed K S s f g α β) :
    Cut K S s J α β := by
  classical
  intro A B w hw
  obtain ⟨hf,hg,h⟩ := h
  let l := fun i x => if hb : Nonempty B then f i (w x (Classical.choice hb)) else 0
  let r := fun i y => if ha : Nonempty A then g i (w (Classical.choice ha) y) else 0
  have hl (x : A) (y : B) (i : J) : l i x = f i (w x y) := by
    dsimp only [l]
    rw [dif_pos (show Nonempty B from ⟨y⟩)]
    exact hf _ _ _ (hw.left x _ y)
  have hr (x : A) (y : B) (i : J) : r i y = g i (w x y) := by
    dsimp only [r]
    rw [dif_pos (show Nonempty A from ⟨x⟩)]
    exact hg _ _ _ (hw.right _ x y)
  obtain ⟨u,hu⟩ := winner (fun i (p : A × B) => l i p.1 + r i p.2)
  refine ⟨fun x y => l (u (x,y)) x + r (u (x,y)) y,
    ⟨⟨l,r,fun i x y => hu (x,y) i,fun x y => ⟨u (x,y),rfl⟩⟩⟩,?_⟩
  intro x y
  obtain ⟨hlo,i,hi⟩ := h (w x y) (hw.inside x y)
  constructor
  · dsimp only
    rw [hl x y,hr x y]
    exact hlo _
  · apply (hu (x,y) i).trans
    simpa only [hl x y,hr x y] using hi

theorem Cut.compl [Fintype I] [DecidableEq I] {K : Pose I → ℝ} {S : Boxes I}
    {s : Finset I} {α β : ℝ} (h : Cut K S sᶜ J α β) : Cut K S s J α β := by
  intro A B w hw
  have hswap : Assembly S sᶜ (fun y x => w x y) := by
    refine ⟨fun y x => hw.inside x y,?_,?_⟩
    · exact fun y x x' i hi => hw.right x x' y i (Finset.mem_compl.mp hi)
    · exact fun y y' x i hi => hw.left x y y' i (by simpa using hi)
  obtain ⟨g,⟨d⟩,hg⟩ := h B A _ hswap
  refine ⟨fun x y => g y x,⟨⟨d.right,d.left,?_,?_⟩⟩,fun x y => hg y x⟩
  · intro i x y
    rw [add_comm]
    exact d.upper i y x
  · intro x y
    obtain ⟨i,hi⟩ := d.hit y x
    exact ⟨i,hi.trans (add_comm _ _)⟩

end OSG.Train
