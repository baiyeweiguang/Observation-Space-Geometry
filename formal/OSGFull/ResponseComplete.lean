import OSGFull.ResponseFamily
import OSGFull.AxialPixelTrack
noncomputable section
open Set OSG.Axial
namespace OSG.Responses

/-- Regular three-view obstruction, including an arbitrary finite
    number of extra views and a finite menu of decoder formulas. -/
theorem three_view (k n : ℕ) (M : ℝ) (hk : 3 ≤ k) (hn : 1 ≤ n) (hM : 0 < M) :
    Fintype.card (Option (Fin (k-1))) = k ∧ obstruction (k-1) n M := by
  have hp : 2 ≤ k-1 := by omega
  obtain ⟨s,hi,hs,hA⟩ := baseline _ hp
  refine ⟨by simp; omega,family hp hn hM s hi hA ?_⟩
  exact fun a ha => track s hp hs hA a M ha.1 ha.2 hM

end OSG.Responses
