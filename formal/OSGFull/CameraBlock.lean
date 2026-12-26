import OSGFull.Six

open Matrix ObsGeom Filter OSG.Border Module
open scoped Topology ContDiff
noncomputable section
namespace OSG.Four
abbrev Index := Fin 3 × Fin 4
abbrev Pixel := Index → Fin 2 → ℝ
abbrev Depth := Index → ℝ
def pair : Index ≃ Fin 2 × Fin 6 := Fintype.equivOfCardEq (by simp)
def cloud (a : Pixel × Depth) (i : Fin 3) : Cloud :=
  fun j => liftRay (a.1 (i,j) 0) (a.1 (i,j) 1) (Real.exp (a.2 (i,j)))
def F (a : Pixel × Depth) : Depth := fun k =>
  shape (cloud a 0) (pair k).2 - shape (cloud a (pair k).1.succ) (pair k).2

def regular (a : Pixel × Depth) :=
  areaSq (off (cloud a 0) 0 1) (off (cloud a 0) 0 2) ≠ 0
def compatible (a : Pixel × Depth) :=
  ∀ i : Fin 2, ∃ R : M3, Proper R ∧ ∃ t : V3, ∀ j : Fin 4,
    cloud a i.succ j = R *ᵥ cloud a 0 j + t

theorem zeros (a : Pixel × Depth) :
    F a = 0 ↔ ∀ i : Fin 2, shape (cloud a 0) = shape (cloud a i.succ) := by
  constructor
  · intro h i
    funext j
    have hh := congrFun h (pair.symm (i,j))
    simp only [F,Equiv.apply_symm_apply,Pi.zero_apply,sub_eq_zero] at hh
    exact hh
  · intro h
    funext j
    exact sub_eq_zero.mpr (congrFun (h (pair j).1) (pair j).2)

theorem lift (a : Pixel × Depth) (ha : regular a) :
    F a = 0 ↔ compatible a := by
  rw [zeros]
  exact forall_congr' fun i => (six _ _).trans (shape_iff_rigid _ _ 0 1 2 ha)

theorem scaling : gauge F (fun _ => 1) := by
  intro x z t h
  have hs (i : Fin 3) :
      cloud (x,z+t • ((fun _ => 1) : Depth)) i = Real.exp t • cloud (x,z) i := by
    funext j k
    fin_cases k <;> simp [cloud,liftRay,Real.exp_add] <;> ring
  rw [zeros] at h ⊢
  intro i
  rw [hs,hs]
  funext k
  rw [scale,scale,h i]

theorem cloud_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun a => cloud a i) := by
  refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
  fin_cases k <;> simp [cloud,liftRay] <;> fun_prop

theorem f_smooth : ContDiff ℝ ∞ F := by
  refine contDiff_pi.mpr fun k => ?_
  exact (contDiff_pi.mp (smooth.comp (cloud_smooth 0)) (pair k).2).sub
    (contDiff_pi.mp (smooth.comp (cloud_smooth (pair k).1.succ)) (pair k).2)

theorem regular_open {a : Pixel × Depth} (ha : regular a) : ∀ᶠ b in 𝓝 a, regular b := by
  let d := fun P : Cloud => areaSq (off P 0 1) (off P 0 2)
  have hd : Continuous d := by unfold d areaSq off dotProduct;fun_prop
  exact (hd.comp (cloud_smooth 0).continuous).continuousAt.eventually_ne ha
end OSG.Four
