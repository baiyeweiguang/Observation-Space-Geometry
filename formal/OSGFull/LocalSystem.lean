import OSGFull.LocalChart
import OSGFull.LocalTiles
open Matrix Module OSG.Four OSG.Border Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type} [Fintype A] [Fintype B]
abbrev Lift (A B : Type) := Row A B → Depth
abbrev Covectors (A B : Type) := Row A B → Depth →L[ℝ] ℝ
def jac (x : Image A B) (z : Lift A B) (r : Row A B) :=
  fderiv ℝ F (read r x,z r)
def normal (x : Image A B) (z : Lift A B) (l : Covectors A B) :
    Image A B →ₗ[ℝ] Row A B → ℝ where
  toFun v r := l r (jac x z r (read r v,0))
  map_add' v w := by
    funext r
    rw [map_add,show (read r v + read r w,(0:Depth)) = (read r v,0)+(read r w,0) by simp,
      map_add,map_add]
    rfl
  map_smul' s v := by
    funext r
    rw [map_smul,show (s • read r v,(0:Depth)) = s • (read r v,0) by simp,map_smul,map_smul]
    rfl

structure Tests (x : Image A B) (z : Lift A B) (l : Covectors A B) : Prop where
  reg : ∀ r, regular (read r x,z r)
  hidden : ∀ r, finrank ℝ (LinearMap.range (restricted (jac x z r)).toLinearMap) = 11
  total : ∀ r, finrank ℝ (LinearMap.range (jac x z r).toLinearMap) = 12
  nz : ∀ r, l r ≠ 0
  left : ∀ r v, l r (restricted (jac x z r) v) = 0
  pivot : ∀ g, (minor (normal x z l) column g).det ≠ 0

theorem spanning {x : Image A B} {z : Lift A B} {l : Covectors A B}
    (h : Tests x z l) : Function.Surjective (normal x z l) := by
  apply triangular level _ column h.pivot
  intro g k hl hn i j
  change l _ (jac _ _ _ (read _ (column _),0)) = 0
  rw [outside g k hl hn,Prod.mk_zero_zero,map_zero,map_zero]

def equations (c : Row A B → Pixel → ℝ) (x : Image A B) := fun r => c r (read r x)
def Eqn (x : Image A B) (z : Lift A B) (r : Row A B) (c : Pixel → ℝ) :=
  c (read r x) = 0 ∧ ContDiffAt ℝ ∞ c (read r x) ∧ fderiv ℝ c (read r x) ≠ 0 ∧
  ∃ V ∈ 𝓝 (z r), ∀ᶠ u in 𝓝 (read r x), c u = 0 ↔ ∃ v ∈ V, compatible (u,v)

theorem system {x : Image A B} {z : Lift A B} {l : Covectors A B}
    (h : Tests x z l) (hz : ∀ r, compatible (read r x,z r)) :
    ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn x z r (c r)) ∧
      ContDiffAt ℝ ∞ (equations c) x ∧ Function.Surjective (fderiv ℝ (equations c) x) := by
  have hh (r : Row A B) : ∃ c : Pixel → ℝ, Eqn x z r c ∧ ∃ a : ℝ, a ≠ 0 ∧
      ∀ d, l r (jac x z r (d,0)) = a * fderiv ℝ c (read r x) d := by
    obtain ⟨c,V,hV,h0,hc,hn,he,hl⟩ :=
      local_equation _ _ (h.reg r) (hz r) (h.hidden r) (h.total r)
    exact ⟨c,⟨h0,hc,hn,V,hV,he⟩,hl (l r) (h.nz r) (h.left r)⟩
  choose c hc ha using hh
  choose a hne he using ha
  have hd (r : Row A B) := (hc r).2.1.differentiableAt (by simp)
  let D := fun r => (fderiv ℝ (c r) (read r x)).comp (read r)
  have hD : fderiv ℝ (equations c) x = ContinuousLinearMap.pi D :=
    ((hasFDerivAt_pi (φ := fun r => c r ∘ read r) (φ' := D)).mpr
      (fun r => (hd r).hasFDerivAt.comp x (read r).hasFDerivAt)).fderiv
  refine ⟨c,hc,contDiffAt_pi.mpr (fun r => (hc r).2.1.comp x (read r).contDiff.contDiffAt),?_⟩
  intro b
  obtain ⟨v,hv⟩ := spanning h (fun r => a r * b r)
  refine ⟨v,?_⟩
  rw [hD]
  funext r
  exact mul_left_cancel₀ (hne r) ((he r (read r v)).symm.trans (congrFun hv r))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem family (h : X → Image A B) (a : X) (z : X → Lift A B) (l : Covectors A B)
    (hh : ContDiffAt ℝ 1 h a) (hi : Function.Injective (fderiv ℝ h a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hc : ContinuousAt z a) (hv : ∀ᶠ u in 𝓝 a, ∀ r, compatible (read r (h u),z u r))
    (ht : Tests (h a) (z a) l) :
    ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h a) (z a) r (c r)) ∧
      ContDiffAt ℝ ∞ (equations c) (h a) ∧ Defines h a (equations c) := by
  obtain ⟨c,hc',hg,hs⟩ := system ht hv.self_of_nhds
  refine ⟨c,hc',hg,chart_completion h a _ hh (hg.of_le (by simp)) hi hs ?_ ?_⟩
  · have hk : ∀ᶠ u in 𝓝 a, ∀ r, c r (read r (h u)) = 0 := by
      apply eventually_all.mpr
      intro r
      obtain ⟨V,hV,hE⟩ := (hc' r).2.2.2
      have h₁ := ((read r).continuous.continuousAt.comp hh.continuousAt).eventually hE
      have h₂ := (continuousAt_pi.mp hc r).preimage_mem_nhds hV
      filter_upwards [h₁,h₂,hv] with u he hu hv'
      exact he.mpr ⟨_,hu,hv' r⟩
    exact hk.mono fun u he => funext (he)
  · rw [finrank_pi]
    have := dimension (A := A) (B := B)
    omega
end OSG.LocalFamily
