import OSGFull.NormalFiber
import OSGFull.MixedBoundDirections
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def read (p : Fin r → X) : (X →L[ℝ] ℝ) →L[ℝ] Coord r :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (p i)

def gradX (K : X × Y → ℝ) : X × Y → (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.inl ℝ X Y).precomp ℝ ∘ fderiv ℝ K

theorem grad_smooth (hk : Smooth K a) : Smooth (gradX K) a :=
  hk.grad.mono fun _ h =>
    ((ContinuousLinearMap.inl ℝ X Y).precomp ℝ : ((X × Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))).contDiff.contDiffAt.comp _ h

theorem grad_right (hk : ContDiffAt ℝ ∞ K a) (u : X) (v : Y) :
    fderiv ℝ (gradX K) a (0,v) u = mixed K a u v := by
  have h := ((ContinuousLinearMap.inl ℝ X Y).precomp ℝ : ((X × Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))).hasFDerivAt.comp a
    ((show ContDiffAt ℝ ∞ (fderiv ℝ K) a from hk.fderiv_right (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [gradX,h.fderiv]
  exact hk.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) (0,v) (u,0)

theorem on_frame (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    (u : Coord r) (j : Fin r) : mixed K a (combination p u) (q j) = u j := by
  simp [combination_apply,ContinuousLinearMap.sum_apply,hp]

theorem along_frame (hk : ContDiffAt ℝ ∞ K a) (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    (v : Coord r) : read p (fderiv ℝ (gradX K) a (0,combination q v)) = v := by
  funext i
  change fderiv ℝ (gradX K) a (0,combination q v) (p i) = v i
  rw [grad_right hk]
  simp [combination_apply,hp]

omit [NormedSpace ℝ X] in
theorem stable {f : X → (Coord r →L[ℝ] Coord r)} {x : X} (hf : ContinuousAt f x)
    (hi : ∀ v, f x v = v) : ∀ᶠ b in 𝓝 x, Function.Surjective (f b) := by
  have h : f x ∈ Set.range (fun e : Coord r ≃L[ℝ] Coord r => (e : Coord r →L[ℝ] Coord r)) :=
    ⟨ContinuousLinearEquiv.refl ℝ _,(ContinuousLinearMap.ext hi).symm⟩
  filter_upwards [hf.eventually (ContinuousLinearEquiv.isOpen.eventually_mem h)] with b hb
  obtain ⟨e,he⟩ := hb
  rw [← he]
  exact e.surjective

end OSG.Normal
