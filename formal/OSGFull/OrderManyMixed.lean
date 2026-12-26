import OSGFull.OrderManyView
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose)
noncomputable section
namespace OSG.OrderMany
variable {ι : Type} [DecidableEq ι] (a : ι → View) (k : ι) {j l : ι}

def residual (j i : ι) (z : Pose) := b a k j z - n a k j z ⬝ᵥ p a k i z
def cosine (j l : ι) (z : Pose) := n a k j z ⬝ᵥ n a k l z
def sweep (i j l : ι) (z : Pose) := beam a k i z ⬝ᵥ crossProduct (n a k j z) (n a k l z)

theorem own_residual (j : ι) : Fixed (residual a k j j) :=
  ⟨0,fun z => self_discrepancy (vary a k z j)⟩

theorem linear_residual (j i : ι) : A1 (residual a k j i) := by
  by_cases h : i = j
  · subst i
    exact (own_residual a k j).linear
  refine (linear_b a k j).sub ((linear_n a k j).dot (linear_p a k i) ?_)
  by_cases hi : k = i
  · exact .inl (fixed_n a k (hi ▸ h))
  · exact .inr (fixed_p a k hi)

theorem fixed_residual {i : ι} (hj : k ≠ j) (hi : k ≠ i) : Fixed (residual a k j i) :=
  (unrelated a k hj).both (unrelated a k hi) (fun u v => rhs u - axis u ⬝ᵥ point v)

theorem linear_cosine (h : j ≠ l) : A1 (cosine a k j l) :=
  (linear_n a k j).dot (linear_n a k l) (apart a k h)

theorem one_factor (i : ι) (h : j ≠ l) : Fixed (cosine a k j l) ∨
    Fixed (residual a k j i) ∨ Fixed (residual a k l i) := by
  by_cases hi : k = i
  · subst i
    by_cases hj : k = j
    · subst j; exact .inr (.inl (own_residual a k _))
    by_cases hl : k = l
    · subst l; exact .inr (.inr (own_residual a k _))
    exact .inl ((fixed_n a k hj).both (fixed_n a k hl) (fun u v => u ⬝ᵥ v))
  by_cases hj : k = j
  · exact .inr (.inr (fixed_residual a k (hj ▸ h) hi))
  exact .inr (.inl (fixed_residual a k hj hi))

theorem linear_cross_point (j i : ι) :
    V1 (fun z => crossProduct (n a k j z) (p a k i z)) := by
  by_cases h : i = j
  · subst j
    have e (z : Pose) : crossProduct (n a k i z) (p a k i z) =
        crossProduct (n a k i z) (a i).C +
        (a i).z • ((vary a k z i).U *ᵥ crossProduct (Pi.single 2 1) (ray (a i))) := by
      rw [p,point,n,map_add,map_smul,pivot_cross]
      rfl
    simp only [e]
    exact ((linear_n a k i).cross (V1.const _) (.inr ⟨_,fun _ => rfl⟩)).add
      ((mul_vec a k i _).scale _)
  refine (linear_n a k j).cross (linear_p a k i) ?_
  by_cases hi : k = i
  · exact .inl (fixed_n a k (hi ▸ h))
  · exact .inr (fixed_p a k hi)

theorem fixed_sweep {i : ι} (hi : k ≠ i) (hj : k ≠ j) (hl : k ≠ l) :
    Fixed (sweep a k i j l) :=
  (fixed_beam a k hi).both (fixed_cross a k hj hl) (fun u v => u ⬝ᵥ v)

theorem linear_sweep (i : ι) (h : j ≠ l) : A1 (sweep a k i j l) := by
  by_cases hi : k = i
  · subst i
    by_cases hj : k = j
    · subst j
      have he : sweep a k k k l = fun z => (-1:ℝ) * (n a k l z ⬝ᵥ
          (vary a k z k).U *ᵥ crossProduct (Pi.single 2 1) (ray (a k))) := by
        funext z
        rw [sweep,← cross_anticomm,dotProduct_neg,neg_one_mul]
        exact congrArg Neg.neg (pivot_triple (vary a k z k) _)
      rw [he]
      exact ((linear_n a k l).dot (mul_vec a k k _) (.inl (fixed_n a k h))).scale _
    by_cases hl : k = l
    · subst l
      have he : sweep a k k j k = fun z => n a k j z ⬝ᵥ
          (vary a k z k).U *ᵥ crossProduct (Pi.single 2 1) (ray (a k)) := by
        funext z
        exact pivot_triple (vary a k z k) _
      rw [he]
      exact (linear_n a k j).dot (mul_vec a k k _) (.inl (fixed_n a k hj))
    exact (linear_beam a k k).dot (linear_cross a k h) (.inr (fixed_cross a k hj hl))
  exact (linear_beam a k i).dot (linear_cross a k h) (.inl (fixed_beam a k hi))

theorem linear_point_sweep (i : ι) (h : j ≠ l) :
    A1 (fun z => p a k i z ⬝ᵥ crossProduct (n a k j z) (n a k l z)) := by
  simp only [p,point,add_dotProduct,smul_dotProduct,smul_eq_mul]
  exact ((V1.const (a i).C).dot (linear_cross a k h) (.inl ⟨_,fun _ => rfl⟩)).add
    ((linear_sweep a k i h).scale (a i).z)

end OSG.OrderMany
