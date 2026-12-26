import OSGFull.OrderManyMixed
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose)
noncomputable section
namespace OSG.OrderMany
variable {ι : Type} [DecidableEq ι] (a : ι → View) (k : ι) {r : ℕ}

def block (j : Fin r → ι) (z : Pose) := axes (vary a k z ∘ j)
def target (j : Fin r → ι) (z : Pose) := offsets (vary a k z ∘ j)
def diff (j : Fin r → ι) (i : ι) (z : Pose) :=
  discrepancy (block a k j z) (target a k j z) (p a k i z)

def terms (j : Fin r → ι) : Prop :=
  A2 (fun z => D (block a k j z)) ∧
  (∀ i, A2 (fun z => normal (block a k j z) (diff a k j i z))) ∧
  (∀ i l, A2 (fun z => tangential (block a k j z) (p a k i z - p a k l z)))

theorem order_one (j : Fin 1 → ι) : terms a k j := by
  refine ⟨?_,fun i => ?_,fun i l => ?_⟩
  · simp only [block,(rank_one _ 0 0).1]
    exact A2.const _
  · simp only [block,(rank_one _ _ 0).2.1]
    exact (linear_residual a k (j 0) i).sq
  · simp only [block,(rank_one _ 0 _).2.2,map_sub]
    exact ((linear_cross_point a k (j 0) i).sub (linear_cross_point a k (j 0) l)).norm

theorem order_two (j : Fin 2 → ι) (hj : Function.Injective j) : terms a k j := by
  have hn : j 0 ≠ j 1 := hj.ne (by decide)
  have hc := linear_cosine a k hn
  refine ⟨?_,fun i => ?_,fun i l => ?_⟩
  · simp only [block,(two_normal _ 0).1]
    exact (A2.const 1).sub hc.sq
  · have h₀ := linear_residual a k (j 0) i
    have h₁ := linear_residual a k (j 1) i
    have he := hc.triple h₀ h₁ (one_factor a k i hn)
    have hs := (h₀.sq.add h₁.sq).sub (he.scale 2)
    simp only [block,(two_normal _ _).2,mul_assoc]
    simp only [mul_assoc] at hs
    exact hs
  · simp only [block,two_tangent,sub_dotProduct]
    exact ((linear_point_sweep a k i hn).sub (linear_point_sweep a k l hn)).sq

end OSG.OrderMany
