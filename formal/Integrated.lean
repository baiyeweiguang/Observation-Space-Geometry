import Integrated.Loop

/-! Public entry point for the real-arithmetic BA development.
Inspect OSGProof.Scene.certifiedBA, OSGProof.Scene.certifiedRun, OSGProof.Scene.run_rate,
OSGProof.Model.chord_order and OSGProof.Scene.decoded_run. -/
namespace OSGProof.Scene
noncomputable section
open Filter Matrix
variable {I K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq I] [DecidableEq K]

/-- From raw scene input to actual reconstructed observations. No hypothesis states
that the Jacobian, Schur solution, point update or chart transformation is correct.
Rank controls linear optimality. The descent claim has its own quantifier over
the halving budget. The reconstruction and safety claims hold at every budget. -/
theorem certifiedBA (G : Scene I K O) (T : Tree I)
    (ht : G.routes T) (hr : G.orth) (hf : G.front)
    (hg : ((G.model none).jac 0).regular) :
    let M := G.model none
    let J := M.jac 0
    M.residual 0 = G.raw ∧
    (∀ x i, HasDerivAt (fun t => M.residual (line 0 x t) i) (J.push x i) 0) ∧
    (∀ x, energy (G.raw+J.push M.predict) ≤ energy (G.raw+J.push x)) ∧
    (∀ z, M.visible z → ∀ d, HasDerivAt (fun t => M.cost (line z d t))
      (-(2 * (J.push (M.correction z) ⬝ᵥ J.push d))) 0) ∧
    (∀ n k e,
              let z := G.globalStep n k
              let p := G.finish z e
              let L := G.model (some z)
              M.visible z ∧ L.visible p ∧ M.residual z = L.residual 0 ∧
              (IsUnit (L.jac 0).D.det → ∀ v,
                energy (L.residual 0 + (L.jac 0).b *ᵥ (G.pointStep z).2) ≤
                energy (L.residual 0 + (L.jac 0).b *ᵥ v)) ∧
              (∀ o, 0 < G.imagePoint T z p o 2) ∧
              (∀ i x y, energy (G.frame z (T i) x-G.frame z (T i) y) = energy (x-y)) ∧
              energy (G.projected T z p) = G.value n k e ∧
              energy (G.projected T z p) ≤ energy G.raw) ∧
    (M.gradient 0 ≠ 0 → ∀ᶠ n : ℕ in atTop, ∀ k e,
       let z := G.globalStep n k
       energy (G.projected T z (G.finish z e)) < energy G.raw) := by
  have hi := G.input_to_normal hr hf hg
  refine ⟨hi.1,hi.2.1,hi.2.2.2,?_,?_,G.world_strict hr hf ht hg⟩
  · intro z hz d
    obtain ⟨hd,_,he⟩ := G.correction_chain hg z hz
    rw [he d,neg_neg]
    exact hd d
  · intro n k e
    obtain ⟨_,_,_,hv,hv',h0,_,_,hp,_⟩ := G.end_to_end hr hf hg n k e
    obtain ⟨hok,hm,hle⟩ := G.world_result hr hf ht n k e
    exact ⟨hv,hv',h0.symm,hp,hok,fun i => G.frame_isometry hr _ (T i),hm,hle⟩
end
end OSGProof.Scene
