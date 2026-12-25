import ObsGeom.Incidence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A linear observation test in three-dimensional translation. D is the oriented
difference operator on any visibility graph. Its action is scalar per vertex.
The same test works with redundant rows of a cycle-space projector. -/
noncomputable section
namespace ObsGeom
open LinearMap Filter
open scoped RealInnerProductSpace Topology

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

theorem gram_null (A : X →ₗ[ℝ] Z) (x : X) :
    adjoint A (A x) = 0 ↔ A x = 0 := by
  constructor
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← adjoint_inner_right, h, inner_zero_right]
  · intro h
    rw [h, map_zero]

theorem triple_gram_null (A B C : X →ₗ[ℝ] Z) (x : X) :
    adjoint A (A x) + adjoint B (B x) + adjoint C (C x) = 0 ↔
      A x = 0 ∧ B x = 0 ∧ C x = 0 := by
  constructor
  · intro h
    have e := congrArg (fun u => ⟪x,u⟫) h
    simp only [inner_add_right, adjoint_inner_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at e
    have a : ‖A x‖^2 = 0 := by nlinarith [sq_nonneg ‖B x‖, sq_nonneg ‖C x‖]
    have b : ‖B x‖^2 = 0 := by nlinarith [sq_nonneg ‖C x‖]
    have c : ‖C x‖^2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp a),
      norm_eq_zero.mp (sq_eq_zero_iff.mp b), norm_eq_zero.mp (sq_eq_zero_iff.mp c)⟩
  · rintro ⟨a,b,c⟩
    simp [a,b,c]

variable {E : Type*} [Fintype E]
abbrev EdgeVec (E : Type*) := EuclideanSpace ℝ E

def scaleEdges (u : E → ℝ) : EdgeVec E →ₗ[ℝ] EdgeVec E where
  toFun z := WithLp.toLp 2 (fun i => u i * z i)
  map_add' z w := by ext i; simp [mul_add]
  map_smul' c z := by ext i; simp [mul_left_comm]

def depthGram (D : X →ₗ[ℝ] EdgeVec E) (u v : E → ℝ) : EdgeVec E →ₗ[ℝ] EdgeVec E :=
  let H := cycles D
  let A := H ∘ₗ scaleEdges u
  let B := H ∘ₗ scaleEdges v
  adjoint H ∘ₗ H + adjoint A ∘ₗ A + adjoint B ∘ₗ B

def translationImage (D : X →ₗ[ℝ] EdgeVec E) (u v : E → ℝ) : Prop :=
  ∃ h x y, (∀ e, 0 < (D h) e) ∧
    (∀ e, D x e / D h e = u e) ∧ (∀ e, D y e / D h e = v e)

theorem translation_spectral (D : X →ₗ[ℝ] EdgeVec E) (u v : E → ℝ) :
    translationImage D u v ↔ ∃ z : EdgeVec E, (∀ e, 0 < z e) ∧ depthGram D u v z = 0 := by
  have gh (z : EdgeVec E) : depthGram D u v z = 0 ↔ (∃ h, D h = z) ∧
      (∃ x, D x = scaleEdges u z) ∧ (∃ y, D y = scaleEdges v z) := by
    rw [potential_iff D, potential_iff D, potential_iff D]
    exact triple_gram_null (cycles D) (cycles D ∘ₗ scaleEdges u) (cycles D ∘ₗ scaleEdges v) z
  constructor
  · rintro ⟨h,x,y,hp,hx,hy⟩
    refine ⟨D h,hp,(gh _).mpr ⟨⟨h,rfl⟩,⟨x,?_⟩,⟨y,?_⟩⟩⟩
    · ext i
      exact (div_eq_iff (hp i).ne').mp (hx i)
    · ext i
      exact (div_eq_iff (hp i).ne').mp (hy i)
  · rintro ⟨z,hp,hg⟩
    obtain ⟨⟨h,rfl⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := (gh z).mp hg
    refine ⟨h,x,y,hp,fun i => ?_,fun i => ?_⟩
    · rw [div_eq_iff (hp i).ne', hx]; rfl
    · rw [div_eq_iff (hp i).ne', hy]; rfl

/- Any interior minimum of a homogeneous quotient on a relatively open cone
is a global Rayleigh minimum on its ambient linear subspace. -/
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem interior_minimum (A : X →ₗ[ℝ] Z) (r : X) (L : ℝ)
    (eq : ‖A r‖^2 = L * ‖r‖^2)
    (localBound : ∀ᶠ x in 𝓝 r, L * ‖x‖^2 ≤ ‖A x‖^2) :
    ∀ v, L * ‖v‖^2 ≤ ‖A v‖^2 := by
  intro v
  have cp : ContinuousAt (fun t : ℝ => r + t • v) 0 := by fun_prop
  have cm : ContinuousAt (fun t : ℝ => r - t • v) 0 := by fun_prop
  have hp : Tendsto (fun t : ℝ => r + t • v) (𝓝 0) (𝓝 r) := by simpa using cp.tendsto
  have hm : Tendsto (fun t : ℝ => r - t • v) (𝓝 0) (𝓝 r) := by simpa using cm.tendsto
  obtain ⟨eps,he,h⟩ := Metric.eventually_nhds_iff.mp
    ((hp.eventually localBound).and (hm.eventually localBound))
  obtain ⟨t,ht,ht'⟩ := exists_between he
  obtain ⟨u,w⟩ := h (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using ht')
  simp only [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real,
     norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,eq] at u w
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith

/-- A dual certificate. The constraints need not be independent. -/
theorem exact_affine_cost (N : X →ₗ[ℝ] Z) (b : Z) (y : X) (s : Z)
    (hs : N (adjoint N s) = N y - b) :
    (∃ p, N p = b ∧ ‖y-p‖^2 = ⟪s, N y - b⟫) ∧
    ∀ q, N q = b → ‖y-q‖^2 = ⟪s, N y - b⟫ + ‖y-adjoint N s-q‖^2 := by
  have c : ⟪s, N y - b⟫ = ‖adjoint N s‖^2 := by
    rw [← hs, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  constructor
  · exact ⟨y-adjoint N s, by rw [map_sub,hs,sub_sub_cancel],
      by rw [sub_sub_cancel,c]⟩
  intro q hq
  let w := y-adjoint N s-q
  have hv : N w = 0 := by unfold w; rw [map_sub, map_sub, hs, hq, sub_sub_cancel, sub_self]
  have hz : ⟪adjoint N s, w⟫ = 0 := by rw [adjoint_inner_left,hv,inner_zero_right]
  rw [c, show y-q = adjoint N s + w by unfold w; abel, norm_add_sq_real,hz,
    mul_zero, add_zero]
end ObsGeom
