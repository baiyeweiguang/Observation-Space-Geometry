import OSGFull.LocalDensity
open Matrix Module OSG.Four OSG.Border Filter ObsGeom OSG.LocalFamily
open scoped Topology ContDiff
noncomputable section
namespace OSG.Segment

/-- An injective strict derivative gives a local left inverse into the
    original coordinates, also for maps with more outputs than inputs. -/
theorem strict_retraction {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : X → Y} {D : X →L[ℝ] Y} {a : X}
    (hd : HasStrictFDerivAt f D a) (hi : Function.Injective D) :
    ∃ g : Y → X, ∀ᶠ x in 𝓝 a, g (f x) = x := by
  obtain ⟨p,hp⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := p.toContinuousLinearMap
  let I := ContinuousLinearEquiv.refl ℝ X
  have he : P.comp D = I.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hp x
  have ht : HasStrictFDerivAt (P ∘ f) I.toContinuousLinearMap a := by
    rw [← he]
    exact P.hasStrictFDerivAt.comp a hd
  exact ⟨ht.localInverse _ I a ∘ P,ht.eventually_left_inverse⟩

abbrev State (A B : Type) := Image A B × (Edge A B → ℝ)
abbrev Data (A B : Type) := Image A B × ℝ × (Row A B → Depth)

variable {A B : Type} [Fintype A] [Fintype B]

def stateTile (r : Row A B) : State A B →L[ℝ] Pixel × Depth :=
  ((read r).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((crop r).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Record all pixels, one log depth, and all four-point consistency residuals. -/
def record (x : State A B) : Data A B :=
  (x.1,x.2 root,fun r => F (stateTile r x))

def recordD (x : State A B) : State A B →L[ℝ] Data A B :=
  let v : State A B →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj root).comp (ContinuousLinearMap.snd ℝ _ _)
  let L := ContinuousLinearMap.pi fun r =>
    (fderiv ℝ F (stateTile r x)).comp (stateTile r)
  (ContinuousLinearMap.fst ℝ _ _).prod (v.prod L)

theorem record_deriv (x : State A B) : HasStrictFDerivAt record (recordD x) x := by
  let v : State A B →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj root).comp (ContinuousLinearMap.snd ℝ _ _)
  have h := (hasStrictFDerivAt_pi (x := x) (φ := fun r y => F (stateTile r y))
    (φ' := fun r => (fderiv ℝ F (stateTile r x)).comp (stateTile r))).mpr
    (fun r => (f_smooth.contDiffAt.hasStrictFDerivAt (by simp)).comp x
      (stateTile r).hasStrictFDerivAt)
  exact (ContinuousLinearMap.fst ℝ _ _).hasStrictFDerivAt.prodMk
    (v.hasStrictFDerivAt.prodMk h)

omit [Fintype A] [Fintype B] in
theorem record_injective {x : State A B} {l : Covectors A B}
    (hc : ∀ r, compatible (stateTile r x)) (ht : Tests x.1 (cropAll x.2) l) :
    Function.Injective (recordD x) := by
  apply (LinearMap.ker_eq_bot (f := (recordD x).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,v⟩ h
  have hu : u = 0 := congrArg Prod.fst h
  have hv : v root = 0 := congrArg (fun d : Data A B => d.2.1) h
  have he (r : Row A B) :
      fderiv ℝ F (read r x.1,crop r x.2) (read r u,crop r v) = 0 :=
    congrArg (fun d : Data A B => d.2.2 r) h
  subst u
  refine Prod.ext rfl (propagation v (fun r => ?_) hv)
  have hs := he r
  rw [map_zero] at hs
  exact depth_constant (ht.reg r) (hc r) (ht.hidden r) hs

theorem record_retraction {x : State A B} {l : Covectors A B}
    (hc : ∀ r, compatible (stateTile r x)) (ht : Tests x.1 (cropAll x.2) l) :
    ∃ recoverState : Data A B → State A B, ∀ᶠ y in 𝓝 x, recoverState (record y) = y :=
  strict_retraction (record_deriv x) (record_injective hc ht)

end OSG.Segment
