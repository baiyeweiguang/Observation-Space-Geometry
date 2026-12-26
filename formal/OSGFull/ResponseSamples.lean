import OSGFull.ResponseIndependent
noncomputable section
open Matrix Module Set OSG.Axial
namespace OSG.Responses
variable {n : ℕ}

def tests (p : ℝ) (a : Fin n → ℝ) (t : ℝ) (i : Fin n) := response p (a i) t
def evaluation (p : ℝ) (a t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (tests p a ∘ t)

theorem sample {p : ℝ} (hp : 0 < p) (a : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Ioo 1 2) (hi : Function.Injective a) :
    ∃ t : Fin n → ℝ, (∀ i, t i ∈ Ioo (1/8:ℝ) (1/4)) ∧ IsUnit (evaluation p a t) := by
  let f := tests p a
  obtain ⟨B,hB,hspan,hind⟩ := exists_linearIndependent ℝ (f '' Ioo (1/8) (1/4))
  letI := hind.finite
  letI := Fintype.ofFinite B
  let A : Matrix B (Fin n) ℝ := Matrix.of fun r => r.val
  have hk : LinearMap.ker A.mulVecLin = ⊥ := by
    apply le_bot_iff.mp
    intro m hm
    change A *ᵥ m = 0 at hm
    apply no_relation hp a ha hi m
    intro x hx
    change m ⬝ᵥ f x = 0
    rw [dotProduct_comm]
    have hh : f x ∈ Submodule.span ℝ B := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_image_of_mem f hx)
    generalize f x = z at hh ⊢
    induction hh using Submodule.span_induction with
    | mem x hx => exact congrFun hm ⟨x,hx⟩
    | zero => exact zero_dotProduct _
    | add x y _ _ ih jh => rw [add_dotProduct,ih,jh,add_zero]
    | smul r x _ ih => rw [smul_dotProduct,ih,smul_zero]
  have hc : Fintype.card (Fin n) ≤ Fintype.card B := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    have hl := (LinearMap.range A.mulVecLin).finrank_le
    rw [hk,finrank_bot,add_zero,finrank_pi] at h
    rw [finrank_pi] at hl
    exact h ▸ hl
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  choose t ht he using fun i => hB (g i).property
  refine ⟨t,ht,Matrix.linearIndependent_rows_iff_isUnit.mp ?_⟩
  change LinearIndependent ℝ (f ∘ t)
  rw [show f ∘ t = Subtype.val ∘ g from funext he]
  exact hind.comp g g.injective

theorem distinct_tracks (n : ℕ) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Ioo 1 2) ∧ Function.Injective a := by
  let a := fun i : Fin n => 1 + ((i.val:ℝ)+1)/(n+1)
  refine ⟨a,fun i => ?_,fun i j he => ?_⟩
  · have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    have hu : ((i.val:ℝ)+1)/(n+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨lt_add_of_pos_right _ (by positivity),by unfold a;linarith⟩
  · unfold a at he
    have h := (div_left_inj' (show (n:ℝ)+1 ≠ 0 by positivity)).mp (add_left_cancel he)
    exact Fin.ext (by exact_mod_cast add_right_cancel h)

end OSG.Responses
