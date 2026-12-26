import OSGFull.RefRankLens
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

abbrev Layout (K P : Type) := (K → V3) × (P → V3)
variable {K P : Type}

def rays (m : K → K) (p : Layout K P) (a : P) (k : K) := p.2 a - p.1 (m k)

def identityRot (K : Type) : K → M3 := fun _ => 1

def exampleAt [DecidableEq K] (k : K) : Layout K P :=
  (fun i => if i = k then 0 else ![1,0,0],fun _ => ![0,0,1])

theorem example_depth [DecidableEq K] (m : K → K) (k : K) (a : P) (i : K) :
    rays m (exampleAt k) a i 2 ≠ 0 := by
  simp only [rays,exampleAt]
  split <;> simp

variable [Fintype P] [DecidableEq P]

theorem stereo {q : P → K → V3} {i j : K}
    (hi : ∀ a, q a i = ![0,0,1]) (hj : ∀ a, q a j = ![-1,0,1]) :
    Injective (stack (identityRot K) q).mulVec := by
  intro v w he
  funext p
  rcases p with ⟨a,k⟩
  have eq (b : K) (r : Fin 2) := congrFun he (a,b,r)
  have h0 := eq i 0
  have h1 := eq i 1
  have h2 := eq j 0
  rw [stack_apply,stack_apply,hi a] at h0 h1
  rw [stack_apply,stack_apply,hj a] at h2
  simp [identityRot,lens,numerator,mulVec,dotProduct,Fin.sum_univ_three] at h0 h1 h2
  fin_cases k
  · exact h0
  · exact h1
  · exact add_left_cancel (h0 ▸ h2)

theorem distinct_example [DecidableEq K] {m : K → K} {i j : K} (h : m i ≠ m j) :
    Injective (stack (identityRot K) (rays m (exampleAt (P := P) (m i)))).mulVec := by
  apply stereo (i := i) (j := j)
  · intro a; simp [rays,exampleAt]
  · intro a
    funext k
    fin_cases k <;> simp [rays,exampleAt,h.symm]

variable [Fintype K]

omit [DecidableEq P] in
theorem rays_rat (m : K → K) (p : Layout K P) (a : P) (k : K) :
    VecRat p (fun s => rays m s a k) := by
  intro i
  exact (RatAt.coord p (fun s => s.2 a i) (by intros; rfl) (by intros; rfl) (by fun_prop)).sub
    (RatAt.coord p (fun s => s.1 (m k) i) (by intros; rfl) (by intros; rfl) (by fun_prop))

omit [Fintype K] [Fintype P] [DecidableEq P] in
theorem unit_rat {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (k : K) :
    MatRat x (fun _ => identityRot K k) := fun _ _ => RatAt.const _ _

theorem regular_generic {m : K → K} {i j : K} (h : m i ≠ m j) :
    Generic (fun p : Layout K P =>
      (∀ a k, rays m p a k 2 ≠ 0) ∧ Injective (stack (identityRot K) (rays m p)).mulVec) := by
  classical
  let x : Layout K P := exampleAt (m i)
  have hd (a : P) (k : K) : rays m x a k 2 ≠ 0 := example_depth _ _ _ _
  have ha := rays_rat m x
  have hg := stack_rat (U := fun _ => identityRot K) (z := rays m) (unit_rat x) ha hd
  apply Generic.and
  · exact simultaneous fun a => simultaneous fun k => (ha a k 2).ne (hd a k)
  · apply hg.maximal.mono
    intro y hy
    have hi : Injective (stack (identityRot K) (rays m x)).mulVec := distinct_example h
    apply (injective_iff_rank _).mpr
    exact le_antisymm (Matrix.rank_le_card_width _) (((injective_iff_rank _).mp hi).symm.trans_le hy)

end OSG.RefRank
