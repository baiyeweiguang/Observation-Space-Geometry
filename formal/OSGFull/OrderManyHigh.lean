import OSGFull.OrderManyLow
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose)
noncomputable section
namespace OSG.OrderMany
variable {ι : Type} [DecidableEq ι] (a : ι → View) (k : ι) {s t u : ι}

theorem determinant_axis (A : M3) :
    A.det = A 0 ⬝ᵥ crossProduct (A 1) (A 2) := by
  rw [triple_product_eq_det]
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> rfl

def gap (s i : ι) (z : Pose) := b a k s z - n a k s z ⬝ᵥ (a i).C

theorem linear_gap (s i : ι) : A1 (gap a k s i) :=
  (linear_b a k s).sub ((linear_n a k s).dot (V1.const (a i).C) (.inr ⟨_,fun _ => rfl⟩))

theorem fixed_gap (i : ι) (hs : k ≠ s) : Fixed (gap a k s i) :=
  (unrelated a k hs).map (fun v => rhs v - axis v ⬝ᵥ (a i).C)

theorem fixed_own_gap (i : ι) : Fixed (gap a k i i) := by
  refine ⟨(a i).z,fun z => ?_⟩
  change (a i).z + n a k i z ⬝ᵥ (a i).C - n a k i z ⬝ᵥ (a i).C = _
  exact add_sub_cancel_right _ _

theorem linear_cofactor (i : ι) (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) :
    V1 (fun z => gap a k s i z • crossProduct (n a k t z) (n a k u z)) := by
  refine (linear_cross a k htu).smul (linear_gap a k s i) ?_
  by_cases hs : k = s
  · subst s
    exact .inr (fixed_cross a k hst hsu)
  exact .inl (fixed_gap a k i hs)

theorem linear_contraction_term (i : ι) (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) :
    A1 (fun z => gap a k s i z * sweep a k i t u z) := by
  refine (linear_gap a k s i).mixed (linear_sweep a k i htu) ?_
  by_cases hs : k = s
  · subst s
    by_cases hi : k = i
    · subst i
      exact .inl (fixed_own_gap a k k)
    exact .inr (fixed_sweep a k hi hst hsu)
  exact .inl (fixed_gap a k i hs)

def vector (j : Fin 3 → ι) (i : ι) (z : Pose) :=
  Many.cramer (block a k j z) (target a k j z) (vary a k z i)

variable (j : Fin 3 → ι) (hj : Function.Injective j)
include hj

theorem linear_delta : A1 (fun z => (block a k j z).det) := by
  simp only [determinant_axis]
  refine (linear_n a k (j 0)).dot (linear_cross a k (show j 1 ≠ j 2 from hj.ne (by decide))) ?_
  by_cases h : k = j 0
  · subst k
    exact .inr (fixed_cross a _ (hj.ne (by decide)) (hj.ne (by decide)))
  exact .inl (fixed_n a k h)

theorem linear_vector (i : ι) : V1 (vector a k j i) := by
  have h01 : j 0 ≠ j 1 := hj.ne (by decide)
  have h12 : j 1 ≠ j 2 := hj.ne (by decide)
  have h20 : j 2 ≠ j 0 := hj.ne (by decide)
  unfold vector
  simp only [Many.cramer,Many.cofactor]
  exact ((linear_cofactor a k i h01 h12 h20.symm).add
    (linear_cofactor a k i h12 h20 h01.symm)).add (linear_cofactor a k i h20 h01 h12.symm)

theorem linear_contraction (i : ι) :
    A1 (fun z => beam a k i z ⬝ᵥ vector a k j i z) := by
  have h01 : j 0 ≠ j 1 := hj.ne (by decide)
  have h12 : j 1 ≠ j 2 := hj.ne (by decide)
  have h20 : j 2 ≠ j 0 := hj.ne (by decide)
  simp only [vector,Many.cramer,Many.cofactor,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact ((linear_contraction_term a k i h01 h12 h20.symm).add
    (linear_contraction_term a k i h12 h20 h01.symm)).add
      (linear_contraction_term a k i h20 h01 h12.symm)

theorem order_three : terms a k j := by
  have hd := linear_delta a k j hj
  refine ⟨?_,fun i => ?_,fun i l => ?_⟩
  · simp only [(rank_three _ 0 0).1]
    exact hd.sq
  · have he (z : Pose) : normal (block a k j z) (diff a k j i z) =
        norm2 (vector a k j i z) - 2*(a i).z*((block a k j z).det *
          (beam a k i z ⬝ᵥ vector a k j i z)) +
        ((a i).z^2*norm2 (ray (a i))) * (block a k j z).det^2 := by
      have hh := three_normal (block a k j z) (target a k j z) (vary a k z i)
      rw [mul_assoc (2 * _),mul_right_comm ((vary a k z i).z^2)] at hh
      exact hh
    simp only [he]
    exact ((linear_vector a k j hj i).norm.sub
      ((hd.mul (linear_contraction a k j hj i)).scale _)).add (hd.sq.scale _)
  · simp only [(rank_three _ 0 _).2.2]
    exact A2.const _

end OSG.OrderMany
