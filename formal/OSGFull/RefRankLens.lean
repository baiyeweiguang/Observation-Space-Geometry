import OSGFull.RefRankHessian
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

def VecRat (x : X) (q : X → V3) := ∀ i, RatAt x (fun y => q y i)

theorem RatAt.coord (x : X) (f : X → ℝ)
    (ha : ∀ u v, f (u+v) = f u + f v) (hs : ∀ (a : ℝ) u, f (a • u) = a • f u)
    (hc : Continuous f) : RatAt x f :=
  RatAt.linear x { toFun := f, map_add' := ha, map_smul' := hs, cont := hc }

variable {q : X → V3}

theorem VecRat.sub {p : X → V3} (h : VecRat x q) (g : VecRat x p) :
    VecRat x (fun y => q y - p y) := fun i => (h i).sub (g i)

theorem MatRat.mv {U : X → M3} (h : MatRat x U) (g : VecRat x q) :
    VecRat x (fun y => U y *ᵥ q y) :=
  fun i => RatAt.sum Finset.univ (fun j y => U y i j * q y j) fun j => (h i j).mul (g j)

theorem VecRat.turn (h : VecRat x q) : MatRat x (fun y => RefRank.turn (q y)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [RefRank.turn] <;>
    first | exact h _ | exact (h _).neg | exact RatAt.const _ _

theorem VecRat.motion (h : VecRat x q) : MatRat x (fun y => RefRank.motion (q y)) := by
  intro i j
  by_cases he : j.1 = 0
  · simp only [RefRank.motion,Matrix.of_apply,if_pos he]
    exact RatAt.const _ _
  · simp only [RefRank.motion,Matrix.of_apply,if_neg he]
    exact h.turn _ _

theorem VecRat.num (h : VecRat x q) : MatRat x (fun y => numerator (q y)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [numerator] <;>
    first | exact h _ | exact (h _).neg | exact RatAt.const _ _

theorem VecRat.lens (h : VecRat x q) (hn : q x 2 ≠ 0) :
    MatRat x (fun y => RefRank.lens (q y)) := by
  intro i j
  simp only [RefRank.lens,Matrix.smul_apply,smul_eq_mul,pow_two]
  exact (((h 2).mul (h 2)).inv (mul_ne_zero hn hn)).mul (h.num i j)

theorem VecRat.feature {U : X → M3} (h : VecRat x q) (hu : MatRat x U)
    (hn : q x 2 ≠ 0) : MatRat x (fun y => RefRank.feature (U y) (q y)) :=
  ((h.lens hn).mul hu).tr.mul ((h.lens hn).mul h.motion)

theorem VecRat.rotation (h : VecRat x q) : MatRat x (fun y => Pose.rot (q y) 1) := by
  have hl : MatRat x (fun y => Pose.left (q y) 1) := by
    intro i j
    exact (RatAt.const _ ((1 : M3) i j)).sub ((RatAt.const _ (1/2)).mul (h.turn i j))
  exact (hl.inv (Pose.left_unit _ _)).mul hl.tr

variable {K P I J : Type} {U : X → K → M3} {z : X → P → K → V3}

theorem side_rat (f : I → K) (hu : ∀ k, MatRat x (fun y => U y k))
    (hz : ∀ a k, VecRat x (fun y => z y a k)) (hn : ∀ a k, z x a k 2 ≠ 0) :
    MatRat x (fun y => side f (U y) (z y)) :=
  fun a i => (hz a.1 (f i.1)).feature (hu (f i.1)) (hn _ _) a.2 i.2

variable [DecidableEq P]

theorem stack_rat (hu : ∀ k, MatRat x (fun y => U y k))
    (hz : ∀ a k, VecRat x (fun y => z y a k)) (hn : ∀ a k, z x a k 2 ≠ 0) :
    MatRat x (fun y => stack (U y) (z y)) := by
  intro r c
  by_cases he : r.1 = c.1
  · simp only [stack,Matrix.of_apply,if_pos he]
    exact (((hz r.1 r.2.1).lens (hn _ _)).mul (hu _)) _ _
  · simp only [stack,Matrix.of_apply,if_neg he]
    exact RatAt.const _ _

variable [Fintype K] [Fintype P]

theorem cross_rat (f : I → K) (g : J → K) (hu : ∀ k, MatRat x (fun y => U y k))
    (hz : ∀ a k, VecRat x (fun y => z y a k)) (hn : ∀ a k, z x a k 2 ≠ 0)
    (hi : Function.Injective (stack (U x) (z x)).mulVec) :
    MatRat x (fun y => crossBlock f g (U y) (z y)) := by
  have hs := stack_rat hu hz hn
  have hm := (hs.tr.mul hs).inv (hessian_pos hi).isUnit
  exact ((side_rat f hu hz hn).tr.mul hm.neg).mul (side_rat g hu hz hn)

end OSG.RefRank
