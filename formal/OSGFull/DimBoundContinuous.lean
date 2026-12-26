import OSGFull.AntipodeWidth
open Metric Set OSG.Antipode
noncomputable section
namespace OSG.DimBound

abbrev Space (n : ℕ) := Fin n → ℝ
variable {P d : ℕ}

theorem no_small_injection {U : Set (Space P)} (ho : IsOpen U) (hu : U.Nonempty)
    (f : Space P → Space d) (hc : ContinuousOn f U) (hi : InjOn f U) : P ≤ d := by
  by_contra! hd
  cases P with
  | zero => omega
  | succ P =>
    let j := Fin.castLEEmb (show d ≤ P by omega)
    let pad := fun x : Space d => fun k : Fin P => ∑ i, if j i=k then x i else 0
    have hp : Continuous pad := by
      apply continuous_pi
      intro k
      unfold pad
      apply continuous_finset_sum
      intro i _
      by_cases h : j i=k
      · simp only [if_pos h];exact continuous_apply i
      · simp only [if_neg h];exact continuous_const
    have read (x : Space d) : pad x ∘ j = x := by funext i;simp [pad,j.injective.eq_iff]
    obtain ⟨a,ha⟩ := hu
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho a ha
    let move := fun x : Space (P+1) => a + (r/2) • x
    have hm : MapsTo move (sphere 0 1) U := by
      intro x hx
      rw [mem_sphere,dist_zero_right] at hx
      apply hs
      rw [mem_ball,dist_eq_norm]
      simp only [move,add_sub_cancel_left,norm_smul,hx,mul_one,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r/2)]
      linarith
    have hmc : Continuous move := by unfold move;fun_prop
    obtain ⟨x,hx,e⟩ := borsuk_ulam (pad ∘ f ∘ move)
      (hp.comp_continuousOn (hc.comp hmc.continuousOn hm))
    have hx' : -x ∈ sphere (0:Space (P+1)) 1 := by
      simpa only [mem_sphere,dist_zero_right,norm_neg] using hx
    have he : f (move x) = f (move (-x)) := by
      rw [← read (f (move x)),← read (f (move (-x)))]
      exact congrArg (fun z : Space P => z ∘ j) e
    have ht := hi (hm hx) (hm hx') he
    have hv : x = -x := smul_right_injective _ (by positivity : r/2 ≠ 0) (add_left_cancel ht)
    have hz : x = 0 := by
      funext i
      change x i = 0
      have hh : x i = -x i := congrFun hv i
      linarith
    simp [hz] at hx

/-- An open response patch admitting a continuous lift to the observation domain
requires at least P continuous real parameters, for an arbitrary decoding rule. -/
theorem continuous_encoder {X : Type*} [TopologicalSpace X] {U : Set (Space P)} {V : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) (response : X → Space P)
    (lift : Space P → X) (hl : ContinuousOn lift U) (hm : MapsTo lift U V)
    (hr : ∀ y ∈ U, response (lift y) = y)
    (encode : X → Space d) (hc : ContinuousOn encode V)
    (decode : Space d → Space P) (he : ∀ x ∈ V, decode (encode x) = response x) : P ≤ d := by
  apply no_small_injection ho hu (encode ∘ lift) (hc.comp hl hm)
  intro x hx y hy e
  calc
    x = decode (encode (lift x)) := (hr x hx).symm.trans (he _ (hm hx)).symm
    _ = decode (encode (lift y)) := congrArg decode e
    _ = y := (he _ (hm hy)).trans (hr y hy)

end OSG.DimBound
