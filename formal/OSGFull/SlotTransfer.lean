import OSGFull.SlotSlope
import OSGFull.SlotReindex
open Set Filter Matrix OSG.Flow OSG.Train OSG.RefRank OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I] [DecidableEq I] {F : Pose I → ℝ} {A : I → ℝ} {S : Boxes I}

theorem cut_entry (D : RefRank.Cut I) {x : Pose I} (h : ContDiffAt ℝ 2 F x)
    (A : I → ℝ) :
    ((J (Flow.row (primary F A)) (pack x)).submatrix (splitIndex D) (splitIndex D)).toBlocks₁₂ =
    -cutMatrix D (flat F) (pack x) := by
  have hq : ContDiffAt ℝ 2 (penalty A 0) x := (fixed_smooth A 0).contDiffAt.of_le two_le
  have hu : ContDiffAt ℝ 2 (penalty A 0 - F) (nest (pack x)) := hq.sub h
  have hv : ContDiffAt ℝ 2 F (nest (pack x)) := h
  ext i j
  have hne : i.1.val ≠ j.1.val := fun e => (Finset.mem_compl.mp j.1.property) (e ▸ i.1.property)
  change J (Flow.row (flat (penalty A 0 - F))) (pack x) (i.1.val,i.2) (j.1.val,j.2) =
    -(second (flat F) (pack x) (basisVector j.1.val j.2) (basisVector i.1.val i.2))
  rw [j_second (flat_two hu)]
  change second (flat (penalty A 0 - F)) (pack x) (basisVector j.1.val j.2) (basisVector i.1.val i.2) = _
  rw [flat_second hu,flat_second hv,nested,second_sub hq h,penalty_mixed A x hne,zero_sub]

theorem block_identity (D : RefRank.Cut I) {x : Pose I} (h : ContDiffAt ℝ 2 F x) :
    ((J (Flow.row (flat F)) (pack x)).submatrix (splitIndex D) (splitIndex D)).toBlocks₁₂ =
    cutMatrix D (flat F) (pack x) := by
  have hv : ContDiffAt ℝ 2 F (nest (pack x)) := h
  ext i j
  exact j_second (flat_two hv) (i.1.val,i.2) (j.1.val,j.2)

theorem dual_cut (hs : Windows S) (hp : ∀ p, Positive (penalty A p-F) (box S))
    {x : Pose I} (hx : x ∈ interior (box S)) (h : ContDiffAt ℝ 2 F x)
    (hd : ContDiffAt ℝ 2 (dual F S A) (slope F A x)) (D : RefRank.Cut I) :
    (cutMatrix D (flat (dual F S A)) (pack (slope F A x))).rank = (cutMatrix D (flat F) (pack x)).rank := by
  have hm := (regular hs (hp 0)).pos _ (interior_subset (interior_pack hx))
  have he := Leg.block_rank _ (reindex_pos _ hm (splitIndex D)) _ (cut_entry D h A)
  rw [Matrix.inv_submatrix_equiv,← slope_value hs hp hx,block_identity D hd] at he
  exact he

theorem transfer (hs : Windows S) (h₀ : box S ∈ 𝓝 0) (hf : Smooth F 0) (hm : IsLocalMin F 0)
    (hp : ∀ p, Positive (penalty A p-F) (box S)) (hd : Smooth (dual F S A) 0) :
    ∃ u : Pose I → Pose I, u 0=0 ∧ ContinuousAt u 0 ∧
      ∀ᶠ x in 𝓝 (0:Pose I), ∀ D : RefRank.Cut I,
        (cutMatrix D (flat (dual F S A)) (pack (u x))).rank =
        (cutMatrix D (flat F) (pack x)).rank := by
  have h0 := slope_zero A hm (hf.atPoint.differentiableAt (by simp))
  have hc := slope_cont hs h₀ (hp 0)
  have ht := hc.tendsto
  rw [h0] at ht
  refine ⟨slope F A,h0,hc,?_⟩
  filter_upwards [interior_mem_nhds.mpr h₀,hf,ht.eventually hd] with x hx h h'
  exact dual_cut hs hp hx (h.of_le two_le) (h'.of_le two_le)

end OSG.Slot
