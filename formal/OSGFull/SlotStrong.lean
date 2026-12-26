import OSGFull.SlotCurvature
open Set Filter OSG.Train OSG.Normal OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem second_sub {F G : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 F x) (hg : ContDiffAt ℝ 2 G x)
    (v w : X) : second (F-G) x v w = second F x v w - second G x v w := by
  have he : fderiv ℝ (F-G) =ᶠ[𝓝 x] fderiv ℝ F - fderiv ℝ G := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold second
  rw [he.fderiv_eq,fderiv_sub
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)]
  rfl

theorem frozen {F : X × Z → ℝ} {x : X} {z : Z} (h : ContDiffAt ℝ 2 F (x,z)) (v w : X) :
    second (fun y => F (y,z)) x v w = second F (x,z) (v,0) (w,0) := by
  have hc : ContDiffAt ℝ 2 (fun y => F (y,z)) x :=
    h.comp (f := fun y => (y,z)) x (by fun_prop)
  apply (second_rate hc v w).unique
  apply (second_rate h (v,0) (w,0)).congr_of_eventuallyEq
  have ht := (along_rate (x,z) (v,(0:Z))).continuousAt.tendsto
  rw [along_zero] at ht
  filter_upwards [ht.eventually (h.eventually (by norm_num))] with t hh
  have eq : along (x,z) (v,(0:Z)) t = (along x v t,z) := by
    simp [along,Prod.smul_mk,Prod.mk_add_mk]
  rw [eq] at hh ⊢
  have d := (hasFDerivAt_id (along x v t) (𝕜 := ℝ)).prodMk
    (hasFDerivAt_const z (along x v t) (𝕜 := ℝ))
  exact DFunLike.congr_fun (((hh.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun y => (y,z)) (along x v t) d).fderiv) w

theorem hessian_upper {F : X → ℝ} {x : X} {C : ℝ} (h : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (v : X) : second F x v v ≤ C * ‖v‖ ^ 2 := by
  let B := fderiv ℝ (fderiv ℝ F) x
  calc
    _ ≤ ‖B v v‖ := le_abs_self _
    _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
    _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
    _ ≤ C * ‖v‖ ^ 2 := by rw [sq,← mul_assoc];gcongr

def Positive (F : X → ℝ) (U : Set X) :=
  ∀ x ∈ U, ContDiffAt ℝ 2 F x ∧ ∀ v : X, v ≠ 0 → 0 < second F x v v

theorem Positive.minimum {F : X → ℝ} {U : Set X} (h : Positive F U) (hc : Convex ℝ U)
    {x : X} (hx : x ∈ U) (he : fderiv ℝ F x = 0) : IsMinOn F U x := by
  apply isMinOn_iff.mpr
  intro y hy
  by_cases e : y=x
  · exact e.symm ▸ le_rfl
  let d := y-x
  let f := fun t : ℝ => x + t • d
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := h (f t) (hc.add_smul_sub_mem hx hy ht)
  have hh := Flow.strict_directional_test (fun t => F (f t)) (fun t => fderiv ℝ F (f t) d)
    (fun t => second F (f t) d d)
    (fun t ht => ((hm t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (MixedBound.affine_deriv x d t))
    (fun t ht => MixedBound.affine_twice F x d t (hm t ht).1)
    (by simp [f,he]) (fun t ht => (hm t ht).2 d (sub_ne_zero.mpr e))
  simpa [f,d] using hh.le

variable {I : Type} [Fintype I]
def frozenCost (K : Pose I × Z → ℝ) (A : I → ℝ) (b : Pose I × Z) :=
  penalty A b.1 - fun y => K (y,b.2)

theorem uniform (K : Pose I × Z → ℝ) {S : Boxes I} {W : Set Z} (hs : Windows S)
    (hw : IsCompact W) (hc : ∀ p ∈ box S ×ˢ W, ContDiffAt ℝ 2 K p) :
    ∃ C : ℝ, 0<C ∧ ∀ A : I → ℝ, (∀ i, C ≤ A i) → ∀ p, ∀ z ∈ W,
      Positive (frozenCost K A (p,z)) (box S) := by
  obtain ⟨C,hC,hb⟩ := MixedBound.hessian_bound K _ ((box_compact hs).prod hw) hc
  refine ⟨C,hC,fun A ha p z hz x hx => ?_⟩
  have hk := hc (x,z) ⟨hx,hz⟩
  have hf : ContDiffAt ℝ 2 (fun y => K (y,z)) x :=
    hk.comp (f := fun y => (y,z)) x (by fun_prop)
  have hp : ContDiffAt ℝ 2 (penalty A p) x := (fixed_smooth A p).contDiffAt.of_le two_le
  refine ⟨hp.sub hf,fun v hv => ?_⟩
  change 0 < second (penalty A p - fun y => K (y,z)) x v v
  rw [second_sub hp hf,frozen hk,sub_pos]
  have h := hessian_upper (hb (x,z) ⟨hx,hz⟩) (v,0)
  exact lt_of_le_of_lt (by simpa [Prod.norm_def] using h) (penalty_positive hC ha p x v hv)

end OSG.Slot
