import OSGFull.LocalTransfer
open Matrix Module OSG.Four OSG.Border Filter ObsGeom Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

/-- The four cameras and five landmarks in the text. Rescale all positions by
    1/4 to normalize the first axial depth to one. -/
def witness : Model Unit Unit :=
  (fun _ i j => (1 : M3) i j,
   Sum.elim ![![0,0,0],![-1/4,0,0],![0,-1/4,0]] (fun _ => ![-1/4,-1/4,-1/4]),
   Sum.elim ![![1/4,0,1],![0,1/4,5/4],![-1/4,-1/4,6/4],![2/4,2/4,7/4]]
      (fun _ => ![-2/4,-1/4,5/4]))

theorem visible_witness : fixed witness ∧ calibrated witness ∧ valid (samples witness) ∧
    P witness (.inl 0) 2 = 1 := by
  refine ⟨⟨rfl,by funext i; fin_cases i <;> rfl⟩,fun i => ?_,?_,rfl⟩
  · change Proper 1
    simp [Proper]
  · rintro ⟨i,j⟩
    change 0 < ((1 : M3) *ᵥ P witness j + T witness i) 2
    rw [one_mulVec]
    have hh (x y z : ℝ) : ![x,y,z] 2 = z := rfl
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
      first | (fin_cases i <;> fin_cases j <;> norm_num [P,T,witness,hh]) |
        (fin_cases i <;> norm_num [P,T,witness,hh]) |
        (fin_cases j <;> norm_num [P,T,witness,hh]) | norm_num [P,T,witness,hh]

variable {A B X : Type} [Fintype A] [Fintype B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem from_template (s : X → Model A B) (U : Set X)
    (hu : IsOpen U) (hU : IsPreconnected U)
    (hs : AnalyticOnNhd ℝ s U) (hi : ∀ a ∈ U, Function.Injective (fderiv ℝ s a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ x ∈ U, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = 1)
    (hp : ∀ x ∈ U, valid (samples (s x)))
    (hw : ∀ i, check i witness ≠ 0)
    (hw' : clone witness ∈ s '' U)
    (V : Set X) (ho : IsOpen V) (hV : V ⊆ U) (hv : V.Nonempty) :
    let q := samples ∘ s
    let h := picture ∘ q
    ∃ x ∈ V, ∀ᶠ a in 𝓝 x, Function.Injective (fderiv ℝ h a) ∧
      ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h a) (cropAll (logZ (q a))) r (c r)) ∧
        ContDiffAt ℝ ∞ (equations c) (h a) ∧ Defines h a (equations c) := by
  obtain ⟨a,ha,he⟩ := hw'
  apply generic_family s U hu hU hs hi dim hf hp _ V ho hV hv
  intro i
  exact ⟨a,ha,by rw [he]; exact transfer witness hw i⟩
end OSG.LocalFamily
