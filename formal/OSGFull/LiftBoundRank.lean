import OSGFull.LiftBoundSDP
open Set Filter OSG.DimBound Asymptotics
noncomputable section
namespace OSG.LiftBound

variable {r d P : ℕ}

/-- Arbitrary coefficient sets and arbitrary choices of the lifts are
allowed, with the test directions held fixed over the response patch. -/
theorem open_patch {U : Set (Space P)} (ho : IsOpen U) (hu : U.Nonempty)
    (u : Fin P → Space d) (h : ∀ y ∈ U, ∃ T, Lifted r T ∧ ∀ i, support T (u i) (y i)) :
    P ≤ size r d := by
  let B := range (fun z : Fin P × Fin d => u z.1 z.2)
  let R := Algebra.adjoin ℚ B
  haveI : Countable R := adjoin_countable ℚ B (finite_range _)
  obtain ⟨y,hy,hi,he⟩ := independent_patch R ho hu
  obtain ⟨T,hT,hs⟩ := h y hy
  obtain ⟨c,hc⟩ := encode_support T hT u y hs
  let e : Entry r d ≃ Fin (size r d) := Fintype.equivOfCardEq
    ((entry_card r d).trans (Fintype.card_fin _).symm)
  let p : Space (size r d) := c ∘ e.symm
  let A := Algebra.adjoin R (range p)
  apply rank_bound R y hi he p
  intro i
  apply support_algebraic A c (u i) _ _ _ (hc i)
  · intro j
    have hj : c j ∈ range p := ⟨e j,congrArg c (e.symm_apply_apply j)⟩
    exact ⟨⟨c j,Algebra.subset_adjoin hj⟩,rfl⟩
  · intro j
    have hj : u i j ∈ B := ⟨(i,j),rfl⟩
    let a : R := ⟨u i j,Algebra.subset_adjoin hj⟩
    exact ⟨⟨u i j,A.algebraMap_mem a⟩,rfl⟩

theorem response_bound {X : Type*} {V : Set X} {U : Set (Space P)}
    (ho : IsOpen U) (hu : U.Nonempty) (response : X → Space P) (hr : U ⊆ response '' V)
    (u : Fin P → Space d)
    (h : ∀ x ∈ V, ∃ T, Lifted r T ∧ ∀ i, support T (u i) (response x i)) :
    P ≤ (r*(r+1)/2 + d) * (r*(r+1)/2 + 1) := by
  apply open_patch (r := r) ho hu u
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hr hy
  exact h x hx

theorem fourth_root (h : P ≤ size r d) (hp : d < P) :
    (P:ℝ)^(1/4:ℝ) ≤ (2*((d:ℝ)+1))^(1/4:ℝ) * r := by
  have hh : (P:ℝ) ≤ 2*((d:ℝ)+1)*(r:ℝ)^4 := by exact_mod_cast quartic h hp
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg P) hh (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg r)] at hm
  norm_num at hm
  exact hm

theorem growth (d : ℕ) (r : ℕ → ℕ) (h : ∀ᶠ n in atTop, n ≤ size (r n) d) :
    (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) =O[atTop] (fun n => (r n:ℝ)) := by
  apply IsBigO.of_bound ((2*((d:ℝ)+1))^(1/4:ℝ))
  filter_upwards [h,eventually_gt_atTop d] with n hn hd
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact fourth_root hn hd

end OSG.LiftBound
