import OSGFull.CloudEdge
open Matrix ObsGeom OSG.Tracks
noncomputable section
namespace OSG.Cloud

variable {I E : Type} {T : E → Type} [Fintype I] [DecidableEq I]
  [Fintype E] [∀ e, Fintype (T e)] {g : I → Scene}

def loads (m : ∀ e, Edge (T e) I g) (i : I) : V3 := ∑ e, nodal (m e) i
def residual (B : ℝ) (z : V3) (a : Scene) := camera B (atCam a.a a.p) - z
def updated (B : ℝ) (z : V3) (a : Scene) := camera B (atCam a.b a.q) - z

theorem incidence (m : ∀ e, Edge (T e) I g) (u : I → V3) :
    ∑ i, loads m i ⬝ᵥ u i =
      ∑ e, ∑ t, (m e).S t ⬝ᵥ (u ((m e).r t) - u ((m e).l t)) := by
  simp only [loads,sum_dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => weak_form (m e) u

theorem point_energy (B : ℝ) (z f : V3) (a : Scene) (hb : 0 < B) (hv : visible a) :
    let r := residual B z a
    let p := updated B z a
    let δ := change B a
    let n := normal B a f
    p ⬝ᵥ p - r ⬝ᵥ r = 2*((r-n) ⬝ᵥ δ) + δ ⬝ᵥ δ + 2*(f ⬝ᵥ disp B a) + term B a f := by
  intro r p δ n
  have hh : p = r + δ := by unfold p r δ residual updated change v;abel
  have hn : 2 * (n ⬝ᵥ δ) = 2 * (f ⬝ᵥ disp B a) + term B a f :=
    force B a.a a.b a.p a.q f hb hv.1 hv.2
  rw [hh,add_dotProduct,dotProduct_add,dotProduct_add,sub_dotProduct,dotProduct_comm δ r]
  linarith

theorem finite_identity (m : ∀ e, Edge (T e) I g) (B : ℝ) (z : I → V3)
    (hb : 0 < B) (hv : ∀ i, visible (g i)) :
    let r := fun i => residual B (z i) (g i)
    let p := fun i => updated B (z i) (g i)
    let δ := fun i => change B (g i)
    let n := fun i => normal B (g i) (loads m i)
    let u := fun i => disp B (g i)
    (∀ e, (stress (m e))ᵀ = stress (m e) ∧ (stress (m e)).rank ≤ 6 ∧
          stress (m e) * ones (T e) = 0 ∧
          stress (m e) * centered (m e).P (m e).d = (m e).S) ∧
    (∑ i, p i ⬝ᵥ p i) - (∑ i, r i ⬝ᵥ r i) =
      2 * (∑ i, (r i - n i) ⬝ᵥ δ i) + (∑ i, δ i ⬝ᵥ δ i)
      + (∑ e, traceGap (m e) u) + (∑ i, term B (g i) (loads m i)) := by
  intro r p δ n u
  refine ⟨fun e => representation _ _ (m e).rank (m e).center,?_⟩
  have hs : ∑ e, traceGap (m e) u = 2 * ∑ i, loads m i ⬝ᵥ u i := by
    rw [incidence,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => congruent B hb hv (m e)
  rw [hs,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => point_energy B (z i) (loads m i) (g i) hb (hv i)
end OSG.Cloud
