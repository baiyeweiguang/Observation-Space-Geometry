import OSGFull.LegBlocks
noncomputable section
open OSG.Flow Filter Set Matrix
open scoped Topology
namespace OSG.Leg
variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {q : X n → ℝ} {r : X k → ℝ} {S F : X (n ⊕ k) → ℝ}
variable {K : Set (X (n ⊕ k))} {p x : X (n ⊕ k)}

theorem mixed (hq : ContDiff ℝ 2 q) (hr : ContDiff ℝ 2 r)
    (h : Regular S K) (hx : x ∈ interior K) :
    (J (row S) x).toBlocks₁₂ = -(J (row (separate q r-S)) x).toBlocks₁₂ := by
  ext i j
  have ht : (fun y => row (separate q r-S) y (.inl i)) =ᶠ[𝓝 x]
      (fun y => row q (left y) i - row S y (.inl i)) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact partial_left hq hr y (h.diff _ hy) i
  have hq' : DifferentiableAt ℝ (fun z => row q z i) (left x) :=
    ((hq.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have hs := differentiableAt_pi.mp (h.twice _ (interior_subset hx)) (.inl i)
  have hd := (hq'.hasFDerivAt.comp x (left (n := n) (k := k)).hasFDerivAt).sub hs.hasFDerivAt
  have hl : left (n := n) (Pi.single (.inr j) 1) = 0 := by
    ext l
    change (Pi.single (.inr j) 1 : X (n ⊕ k)) (.inl l) = 0
    simp
  let d : X (n ⊕ k) := Pi.single (.inr j) 1
  change fderiv ℝ (fun y => row S y (.inl i)) x d =
    -(fderiv ℝ (fun y => row (separate q r-S) y (.inl i)) x d)
  rw [ht.fderiv_eq]
  change HasFDerivAt (fun y => OSG.Flow.row q (left y) i - OSG.Flow.row S y (.inl i)) _ x at hd
  rw [hd.fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,hl,map_zero,zero_sub,neg_neg]

theorem coordinates (hq : ContDiff ℝ 2 q) (hr : ContDiff ℝ 2 r)
    (h : Regular (separate q r - F) K) (hx : x ∈ interior K)
    (hm : IsMaxOn (fun y => F y - separate q r y - p ⬝ᵥ y) K x) :
    let L := fun u => sSup ((fun y => F y - separate q r y - u ⬝ᵥ y) '' K)
    DifferentiableAt ℝ L p ∧ row L p = -x ∧ DifferentiableAt ℝ (row L) p ∧
    J (row L) p = (J (row (separate q r - F)) x)⁻¹ ∧
    (J (row L) p).toBlocks₁₂.rank = (J (row F) x).toBlocks₁₂.rank := by
  have e (u : X (n ⊕ k)) : (fun y => F y - separate q r y - u ⬝ᵥ y) =
      fun y => -tilt (separate q r - F) u y := by
    funext y
    simp only [tilt,Pi.sub_apply]
    ring
  have hb : IsMinOn (tilt (separate q r - F) p) K x := by
    rw [e] at hm
    exact isMinOn_iff.mpr fun y hy => neg_le_neg_iff.mp (isMaxOn_iff.mp hm y hy)
  simp_rw [e]
  obtain ⟨hd,hg,hd',hw⟩ := at_interior h hx hb
  refine ⟨hd,hg,hd',hw,?_⟩
  change (J (row (slot (separate q r-F) K)) p).toBlocks₁₂.rank = _
  rw [hw]
  apply block_rank _ (h.pos _ (interior_subset hx))
  simpa only [sub_sub_cancel] using mixed hq hr h hx

end OSG.Leg
