import OSGFull.SlotStrong
open Set Filter OSG.Train OSG.Normal OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Boxes I} {W : Set Z} {K : Pose I × Z → ℝ} {A : I → ℝ} {z : Z}

structure Peak (K : Pose I × Z → ℝ) (A : I → ℝ) (S : Boxes I)
    (z : Z) (g : Pose I × Z → Pose I) : Prop where
  zero : g (0,z) = 0
  smooth : Smooth g (0,z)
  optimum : ∀ᶠ b in 𝓝 ((0:Pose I),z), g b ∈ interior (box S) ∧
    IsMinOn (frozenCost K A b) (box S) (g b)

theorem peak [FiniteDimensional ℝ Z] (hs : Windows S) (h₀ : box S ∈ 𝓝 0) (hz : W ∈ 𝓝 z)
    (hk : Smooth K (0,z)) (hm : IsLocalMin (fun y => K (y,z)) 0)
    (hp : ∀ p, ∀ w ∈ W, Positive (frozenCost K A (p,w)) (box S)) :
    ∃ g, Peak K A S z g := by
  let G := frozenCost K A
  have hG : Smooth (Function.uncurry G) ((0,z),0) := by
    let e := fun a : (Pose I × Z) × Pose I => (a.2,a.1.2)
    have he : Smooth e ((0,z),0) := Eventually.of_forall (fun _ => by unfold e;fun_prop)
    have hg := hk.comp (f := e) he
    filter_upwards [hg] with a ha
    exact ((penalty_smooth A).contDiffAt.comp (f := fun a : (Pose I × Z) × Pose I =>
      (a.1.1,a.2)) a (by fun_prop)).sub ha
  have hs' : fderiv ℝ (G (0,z)) 0=0 := by
    have hd : DifferentiableAt ℝ (fun y => K (y,z)) 0 :=
      (hk.atPoint.differentiableAt (by simp)).comp (f := fun y => (y,z)) 0 (by fun_prop)
    change fderiv ℝ (penalty A 0 - fun y => K (y,z)) 0 = _
    rw [fderiv_sub ((fixed_smooth A _).differentiable (by simp) _) hd,
      penalty_zero,hm.fderiv_eq_zero,sub_zero]
  obtain ⟨g,hg,hg',he,_⟩ := implicit_stationary G hG hs'
    (hp 0 z (mem_of_mem_nhds hz) 0 (mem_of_mem_nhds h₀)).2
  have ht := hg'.atPoint.continuousAt.tendsto
  rw [hg] at ht
  refine ⟨g,hg,hg',?_⟩
  filter_upwards [he,ht (interior_mem_nhds.mpr h₀),
    (continuous_snd.tendsto ((0:Pose I),z)) hz] with b hb hi hw
  exact ⟨hi,(hp b.1 b.2 hw).minimum (box_convex hs) (interior_subset hi) hb⟩

theorem smooth_eq {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {f g : X → Y}
    (h : Smooth f x) (he : g =ᶠ[𝓝 x] f) : Smooth g x := by
  filter_upwards [h,he.eventually_nhds] with y hy he'
  exact hy.congr_of_eventuallyEq he'

theorem dual_value {F : Pose I → ℝ} {p x : Pose I} (hx : x ∈ box S)
    (hm : IsMinOn (penalty A p - F) (box S) x) :
    dual F S A p = F x - penalty A p x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have h := isMinOn_iff.mp hm _ hy
  simp only [Pi.sub_apply] at h
  linarith

def Response (F : Pose I → ℝ) (A : I → ℝ) (S : Boxes I) (x : Pose I → Pose I) :=
  x 0 = 0 ∧ Smooth x 0 ∧ ∀ᶠ p in 𝓝 (0:Pose I),
    x p ∈ interior (box S) ∧ IsMinOn (penalty A p - F) (box S) (x p)

theorem response {F : Pose I → ℝ} {g : Pose I × Z → Pose I}
    (h : Peak (fun a => F a.1) A S z g) : Response F A S (fun p => g (p,z)) := by
  have he : Smooth (fun p : Pose I => (p,z)) 0 := Eventually.of_forall fun _ => by fun_prop
  exact ⟨h.zero,h.smooth.comp (f := fun p => (p,z)) he,he.atPoint.continuousAt.eventually h.optimum⟩

theorem dual_smooth {F : Pose I → ℝ} {x : Pose I → Pose I}
    (hf : Smooth F 0) (h : Response F A S x) : Smooth (dual F S A) 0 := by
  have hh : Smooth (F ∘ x) 0 := Smooth.comp (by rw [h.1];exact hf) h.2.1
  apply smooth_eq (f := fun p => F (x p) - penalty A p (x p))
  · filter_upwards [hh,h.2.1] with p hp hx
    exact hp.sub ((penalty_smooth A).contDiffAt.comp (f := fun q => (q,x q)) p (contDiffAt_id.prodMk hx))
  · filter_upwards [h.2.2] with p hp
    exact dual_value (interior_subset hp.1) hp.2

end OSG.Slot
