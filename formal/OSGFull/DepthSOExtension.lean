import OSGFull.DepthSODensity
open Matrix MvPolynomial
noncomputable section
namespace OSG.DepthRing

variable {I J B : Type} [CommRing B] [Algebra ℝ B]

theorem present_surj :
    Function.Surjective (aeval (var (I := I) (J := J)) :
      MvPolynomial (Atom I J) ℝ →ₐ[ℝ] base I J) := by
  have he : (base I J).val.comp (aeval var) = (aeval variableAt :
      MvPolynomial (Atom I J) ℝ →ₐ[ℝ] (Pose I J → ℝ)) := by
    ext a
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  intro b
  have hb : (b : Pose I J → ℝ) ∈ Algebra.adjoin ℝ (Set.range (variableAt (I := I) (J := J))) := b.property
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p,hp⟩ := hb
  refine ⟨p,Subtype.ext ?_⟩
  change ((base I J).val.comp (aeval var)) p = _
  rw [he]
  exact hp

theorem present_eval (p : MvPolynomial (Atom I J) ℝ) (s : Pose I J) :
    evaluate (base I J) s (aeval var p) = eval (fun a => variableAt a s) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,eval_C]
    rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p a hp =>
    rw [map_mul,map_mul,map_mul,aeval_X,eval_X,hp]
    rfl

/-- Universal property of the pose-coordinate algebra. No relations besides
orthogonality and unit determinant are needed, even over a ring with
zero divisors or nilpotents. The camera and landmark types may be infinite. -/
theorem extension (R : I → Mat3 B) (C : I → Fin 3 → B) (X : J → Fin 3 → B)
    (ho : ∀ i, (R i)ᵀ * R i = 1) (hd : ∀ i, (R i).det=1) :
    ∃ f : base I J →ₐ[ℝ] B, ∀ a, f (var a) = tuple R C X a := by
  let π : MvPolynomial (Atom I J) ℝ →+* base I J := (aeval var).toRingHom
  let g : MvPolynomial (Atom I J) ℝ →+* B := (aeval (tuple R C X)).toRingHom
  have hπ : Function.Surjective π := present_surj
  have he : RingHom.ker π ≤ RingHom.ker g := by
    intro p hp
    have h : aeval var p = (0:base I J) := RingHom.mem_ker.mp hp
    apply RingHom.mem_ker.mpr
    apply pose_identity p _ R C X ho hd
    intro s
    rw [← present_eval,h,map_zero]
  let F := RingHom.liftOfSurjective π hπ ⟨g,he⟩
  have hf (p) : F (aeval var p) = aeval (tuple R C X) p :=
    RingHom.liftOfSurjective_comp_apply π hπ ⟨g,he⟩ p
  have hc (c : ℝ) : F (algebraMap ℝ (base I J) c) = algebraMap ℝ B c := by
    simpa only [aeval_C] using hf (MvPolynomial.C c)
  refine ⟨{ F with commutes' := hc },fun a => ?_⟩
  change F (var a) = _
  simpa only [aeval_X] using hf (MvPolynomial.X a)

theorem extension_unique {f g : base I J →ₐ[ℝ] B}
    (h : ∀ a, f (var a) = g (var a)) : f=g := by
  have e : f.comp (aeval var) = g.comp (aeval var) := by
    ext a
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,h]
  apply AlgHom.ext
  intro b
  obtain ⟨p,rfl⟩ := present_surj b
  exact DFunLike.congr_fun e p

end OSG.DepthRing
