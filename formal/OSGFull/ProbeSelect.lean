import OSGFull.ProbeOpenRows
open Matrix Module ObsGeom OSG.Pose Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

theorem select_eight {U : Set V3} (f : V3 → Slot → ℝ) (e : Slot → ℝ) (he : e ≠ 0)
    (h : ∀ m, (∀ x ∈ U, f x ⬝ᵥ m = 0) → ∃ k : ℝ, m = k • e) :
    ∃ X : Tracks, (∀ i, X i ∈ U) ∧ LinearIndependent ℝ (f ∘ X) := by
  classical
  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent ℝ (f '' U)
  letI := hi.finite
  letI := Fintype.ofFinite B
  let A : Matrix B Slot ℝ := Matrix.of fun r => r.val
  have hk : LinearMap.ker A.mulVecLin ≤ Submodule.span ℝ {e} := by
    intro m hm
    change A *ᵥ m = 0 at hm
    suffices hx : ∀ x ∈ U, f x ⬝ᵥ m = 0 by
      obtain ⟨k,hk⟩ := h m hx
      exact Submodule.mem_span_singleton.mpr ⟨k,hk.symm⟩
    intro x hx
    have hh : f x ∈ Submodule.span ℝ B := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_image_of_mem f hx)
    generalize f x = z at hh ⊢
    induction hh using Submodule.span_induction with
    | mem x hx => exact congrFun hm ⟨x,hx⟩
    | zero => exact zero_dotProduct _
    | add x y _ _ ih jh => rw [add_dotProduct,ih,jh,add_zero]
    | smul a x _ ih => rw [smul_dotProduct,ih,smul_zero]
  have hc : Fintype.card (Fin 8) ≤ Fintype.card B := by
    have hb := Submodule.finrank_mono hk
    rw [finrank_span_singleton he] at hb
    have ha := A.mulVecLin.finrank_range_add_finrank_ker
    have hh := (LinearMap.range A.mulVecLin).finrank_le
    rw [finrank_pi,show Fintype.card Slot = 9 by simp [Slot]] at ha
    rw [finrank_pi] at hh
    rw [Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  choose X hx hg using fun i => hB (g i).property
  refine ⟨X,hx,?_⟩
  rw [show f ∘ X = Subtype.val ∘ g from funext hg]
  exact hi.comp g g.injective

theorem vector_ne {M : M3} (hm : M ≠ 0) : vector M ≠ 0 := by
  intro hz
  apply hm
  ext i j
  exact congrFun hz (i,j)

def placement (V : M3) (t : V3) (X : Tracks) : Scene := (Matrix.of.symm V,t,X)

theorem points_in_open {V : M3} {t : V3} (hv : Proper V) (ht : t ≠ 0)
    {U : Set V3} (ho : IsOpen U) (hu : U.Nonempty) (hs : U ⊆ patch V t) :
    ∃ X : Tracks, (∀ i, X i ∈ U) ∧ Eight (placement V t X) := by
  have hl (m : Slot → ℝ) (h : ∀ x ∈ U, observedRow V t x ⬝ᵥ m = 0) :
      ∃ k : ℝ, m = k • vector (V * skew t) := by
    let M : M3 := Matrix.of fun i j => m (i,j)
    obtain ⟨k,hk⟩ := line_from_patch hv ht ho hu hs M h
    refine ⟨k,?_⟩
    funext z
    exact congrFun (congrFun hk z.1) z.2
  obtain ⟨X,hX,hi⟩ := select_eight (observedRow V t) _
    (vector_ne (line_ne hv ht)) hl
  refine ⟨X,hX,eight_of_independent ?_ hi ?_⟩
  · exact ⟨hv,fun j => (hs (hX j)).1,fun j => (hs (hX j)).2.1⟩
  · exact fun j => (hs (hX j)).2.2

end OSG.Probe
