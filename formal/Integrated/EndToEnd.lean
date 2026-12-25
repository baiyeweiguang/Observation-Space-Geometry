import Integrated.Algorithm
import Integrated.Physical
import Curvature

/-! The main theorems start from fixed pinhole measurements, rotations, centers,
anchors and points. The model Jacobian and both normal systems are constructed.
The nondifferentiable trial choice is outside the derivatives. -/
namespace OSGProof.Scene
noncomputable section
open Matrix Filter Topology
variable {I K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq I] [DecidableEq K]
variable (G : Scene I K O)
def inputCost := energy G.raw

theorem cost_at_base (h : G.orth) (hf : G.front) : (G.model none).cost 0 = G.inputCost := by
  unfold Model.cost inputCost
  rw [G.physical h hf]

/-- First-order correctness for every camera/point direction and every scalar row.
The physical starting residual, including the right stereo baseline, is used here. -/
theorem input_to_normal (h : G.orth) (hf : G.front) (hr : ((G.model none).jac 0).regular) :
    let M := G.model none
    let J := M.jac 0
    M.residual 0 = G.raw ∧
    (∀ v i, HasDerivAt (fun t => M.residual (line 0 v t) i) (J.push v i) 0) ∧
    J.pull (J.push M.predict) = -M.gradient 0 ∧
    ∀ x, energy (G.raw + J.push M.predict) ≤ energy (G.raw + J.push x) := by
  have hv := G.initialVisible h hf
  refine ⟨G.physical h hf,(G.model none).jac_correct hv,(G.model none).correction_normal hr 0,?_⟩
  intro x
  rw [← G.physical h hf]
  exact Design.optimal _ hr _ x

theorem correction_chain (hr : ((G.model none).jac 0).regular) (z : Z I K)
    (hz : (G.model none).visible z) :
    let M := G.model none
    let J := M.jac 0
    (∀ v, HasDerivAt (fun t => M.cost (line z v t)) (2*pair (M.gradient z) v) 0) ∧
    J.pull (J.push (M.correction z)) = -M.gradient z ∧
    ∀ v, 2 * (J.push (M.correction z) ⬝ᵥ J.push v) = -(2*pair (M.gradient z) v) := by
  refine ⟨(G.model none).gradient_correct hz,(G.model none).correction_normal hr z,?_⟩
  intro v
  rw [Design.duality,Model.correction_normal _ hr,pair_neg]
  ring

theorem local_chain (z : Z I K) (hv : (G.model none).visible z)
    (hd : IsUnit (((G.model (some z)).jac 0).D.det)) :
    let M := G.model (some z)
    let J := M.jac 0
    M.residual 0 = (G.model none).residual z ∧ M.visible 0 ∧
    (∀ v i, HasDerivAt (fun t => M.residual (line 0 v t) i) (J.push v i) 0) ∧
    ∀ p, energy (M.residual 0 + J.b *ᵥ (G.pointStep z).2) ≤
      energy (M.residual 0 + J.b *ᵥ p) := by
  have hf := G.visible_freeze hv
  exact ⟨G.residual_freeze z,hf,Model.jac_correct _ hf,Design.point_optimal _ hd _⟩

/-- End-to-end safety for one outer call, any finite budget, any correction count,
and the independent point pass on or off. -/
theorem end_to_end (h : G.orth) (hf : G.front) (hr : ((G.model none).jac 0).regular)
    (n k : ℕ) (e : Bool) :
    let M := G.model none
    let J := M.jac 0
    let z := G.globalStep n k
    let L := G.model (some z)
    M.residual 0 = G.raw ∧
    (∀ v i, HasDerivAt (fun t => M.residual (line 0 v t) i) (J.push v i) 0) ∧
    (∀ x, energy (G.raw+J.push M.predict) ≤ energy (G.raw+J.push x)) ∧
    M.visible z ∧ L.visible (G.finish z e) ∧ L.residual 0 = M.residual z ∧
    (∀ v, HasDerivAt (fun t => M.cost (line z v t)) (2*pair (M.gradient z) v) 0) ∧
    J.pull (J.push (M.correction z)) = -M.gradient z ∧
    (IsUnit (L.jac 0).D.det → ∀ p, energy (L.residual 0+(L.jac 0).b *ᵥ (G.pointStep z).2) ≤
      energy (L.residual 0+(L.jac 0).b *ᵥ p)) ∧
    G.value n k e ≤ G.inputCost := by
  obtain ⟨hp,hj,_,hm⟩ := G.input_to_normal h hf hr
  obtain ⟨hv,hv',hs,ht⟩ := G.guarded_step (G.initialVisible h hf) n k e
  obtain ⟨hg,hc,_⟩ := G.correction_chain hr _ hv
  exact ⟨hp,hj,hm,hv,hv',G.residual_freeze _,hg,hc,
    fun hd => (G.local_chain _ hv hd).2.2.2,hs.trans (ht.trans_eq (G.cost_at_base h hf))⟩

theorem strict_from_input (h : G.orth) (hf : G.front) (hr : ((G.model none).jac 0).regular)
    (hn : (G.model none).gradient 0 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k e, G.value n k e < G.inputCost := by
  rw [← G.cost_at_base h hf]
  exact G.downhill (G.initialVisible h hf) hr hn

/-- This bound uses the computed unit predictor, even if it is not accepted. -/
theorem dominates_unit (h : G.orth) (hf : G.front)
    (hu : (G.model none).visible (G.model none).predict) (n k : ℕ) (e : Bool) :
    G.value n k e ≤ (G.model none).cost (G.model none).predict := by
  let M := G.model none
  obtain ⟨_,_,h1,h2⟩ := G.guarded_step (G.initialVisible h hf) n k e
  by_cases hs : M.improves 0 M.predict
  · rw [M.full_first n hs] at h1
    exact h1
  · exact h1.trans (h2.trans (le_of_not_gt fun hw => hs ⟨hu,hw⟩))

/-- Each new input has to encode the accepted previous loss. Physical.lean fixes
the input semantics. Decode.lean supplies a sufficient local check of this equality. -/
theorem trace_safe (X : ℕ → Scene I K O) (n k : ℕ → ℕ) (e : ℕ → Bool)
    (ho : ∀ i, (X i).orth) (hf : ∀ i, (X i).front)
    (link : ∀ i, (X (i+1)).inputCost = (X i).value (n i) (k i) (e i)) :
    Antitone (fun i => (X i).inputCost) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [link]
  have t := (X i).guarded_step ((X i).initialVisible (ho i) (hf i)) (n i) (k i) (e i)
  exact t.2.2.1.trans (t.2.2.2.trans_eq ((X i).cost_at_base (ho i) (hf i)))

end
end OSGProof.Scene
