import OSGFull.RefRankProfile
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

def admissible (s : Scene K P) (x : Params K) (v : V3) :=
  ∀ i, 0 < cameraVector s x i v 2

def trackCost (s : Scene K P) (x : Params K) :=
  ∑ a, sInf (pointLoss s x a '' {v | admissible s x v})

theorem independent {I Y : Type} [Fintype I] (f : I → Y → ℝ) (A : Set Y) (z : I → Y)
    (hz : ∀ i, z i ∈ A) (hm : ∀ u : I → Y, (∀ i, u i ∈ A) →
      ∑ i, f i (z i) ≤ ∑ i, f i (u i)) :
    ∑ i, sInf (f i '' A) = ∑ i, f i (z i) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  apply IsLeast.csInf_eq
  refine ⟨⟨z i,hz i,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  let u : I → Y := Function.update z i v
  have hu : ∀ j, u j ∈ A := by
    intro j
    by_cases h : j = i
    · subst j; simpa [u] using hv
    simpa [u,h] using hz j
  have h := hm u hu
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => f j (u j)) (Finset.mem_univ i)] at h
  have hh : ∑ j ∈ Finset.univ.erase i, f j (z j) = ∑ j ∈ Finset.univ.erase i, f j (u j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [u,(Finset.mem_erase.mp hj).1]
  rw [hh] at h
  simpa [u] using le_of_add_le_add_left h

def gather (u : P → V3) : Points P := fun ij => u ij.1 ij.2
def scatter (v : Points P) : P → V3 := fun a j => v (a,j)

theorem grouped_loss (s : Scene K P) (x : Params K) (u : P → V3) :
    ∑ a, pointLoss s x a (u a) = loss s x (gather u) := rfl

theorem coords (s : Scene K P) (x : Params K) (z : Points P) :
    ∑ a, pointLoss s x a (scatter z a) = loss s x z := rfl

theorem track_at {x : Params K} {w : Points P} (hw : valid s x w)
    (he : profile s x = loss s x w) : trackCost s x = profile s x := by
  have hm : ∀ u : P → V3, (∀ a, u a ∈ {v | admissible s x v}) →
      ∑ a, pointLoss s x a (scatter w a) ≤ ∑ a, pointLoss s x a (u a) := by
    intro u hu
    have h : valid s x (gather u) := fun a => hu a
    rw [coords,grouped_loss,← he]
    exact profile_le h
  have hi := independent (pointLoss s x) {v | admissible s x v} (scatter w) (fun a => hw a) hm
  rw [coords,← he] at hi
  exact hi

theorem track_identity [DecidableEq K] [DecidableEq P] (hs : visible s)
    (he : Exact (orientation s) (sight s)) :
    trackCost s =ᶠ[𝓝 0] profile s := by
  obtain ⟨z,_,_,hm⟩ := solution hs he
  filter_upwards [hm] with x hx
  exact track_at hx.1 hx.2.2

end OSG.RefRank
