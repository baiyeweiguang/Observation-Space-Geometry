import OSGFull.ResponseOpen
import OSGFull.AxialResponse
noncomputable section
open Matrix Set OSG.Axial
open scoped ContDiff
namespace OSG.Responses
variable {n : ℕ}

def average (p A w : ℝ) (a t x : Space n) (i : Fin n) :=
  w * ∑ j, value p A (a j) (t i) (x j)

def row (p : ℝ) (a t : Space n) (i : Fin n) : Space n →L[ℝ] ℝ :=
  ∑ j, response p (a j) (t i) • (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ)

def jac (p w : ℝ) (a t : Space n) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => w • row p a t i

theorem jac_apply (p w : ℝ) (a t x : Space n) :
    jac p w a t x = w • (evaluation p a t *ᵥ x) := by
  funext i
  simp [jac,row,evaluation,tests,mulVec,dotProduct]

variable {p A w : ℝ}
set_option maxHeartbeats 400000 in
theorem differentiable (hp : 0 < p) (hA : 0 < A) (w : ℝ) (a t : Space n)
    (ha : ∀ i, a i ∈ Ioo 1 2) :
    ContDiffAt ℝ 1 (average p A w a t) 0 ∧
    HasFDerivAt (average p A w a t) (jac p w a t) 0 := by
  constructor
  · apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ 1 (fun x : Space n => w * ∑ j, value p A (a j) (t i) (x j)) 0
    refine ContDiffAt.mul (f := fun _ => w) (g := fun x : Space n => ∑ j, value p A (a j) (t i) (x j)) contDiffAt_const ?_
    refine ContDiffAt.sum (s := Finset.univ) (f := fun j (x : Space n) => value p A (a j) (t i) (x j)) ?_
    intro j _
    have h := value_analytic p A (a j) (t i) hp hA (ha j).1 (ha j).2
    exact (h.of_le (by simp : (1:WithTop ℕ∞) ≤ ω)).comp (f := fun x : Space n => x j) 0
      (by fun_prop)
  · refine (hasFDerivAt_pi (φ := fun i x => average p A w a t x i)
      (φ' := fun i => w • row p a t i)).mpr ?_
    intro i
    have h : HasFDerivAt (fun x : Space n => ∑ j, value p A (a j) (t i) (x j))
        (row p a t i) 0 := by
      refine HasFDerivAt.fun_sum (u := Finset.univ) (A' := fun j => response p (a j) (t i) • (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ)) (A := fun j (x : Space n) => value p A (a j) (t i) (x j)) ?_
      intro j _
      exact (value_deriv p A (a j) (t i) hp hA (ha j).1 (ha j).2).comp_hasFDerivAt_of_eq
        0 (hasFDerivAt_apply j _) rfl
    exact h.const_smul w

theorem full_patch (hp : 0 < p) (hA : 0 < A) (hw : 0 < w) (n : ℕ) :
    ∃ a t : Space n, (∀ i, a i ∈ Ioo 1 2) ∧ Function.Injective a ∧
      (∀ i, t i ∈ Ioo (1/8) (1/4)) ∧ ∀ δ, 0 < δ →
        patch (average p A w a t) (positive δ) := by
  obtain ⟨a,ha,hi⟩ := distinct_tracks n
  obtain ⟨t,ht,hM⟩ := sample hp a ha hi
  obtain ⟨hc,hd⟩ := differentiable hp hA w a t ha
  refine ⟨a,t,ha,hi,ht,fun δ hδ => open_patch _ hc ?_ δ hδ⟩
  rw [hd.fderiv]
  intro x y he
  rw [jac_apply,jac_apply] at he
  exact mulVec_injective_of_isUnit hM (smul_right_injective _ hw.ne' he)
end OSG.Responses
