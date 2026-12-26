import OSGFull.DepthDensity
noncomputable section
open Filter Set Matrix ObsGeom
open scoped Topology
namespace OSG.DepthRing
variable {I J E : Type}
structure Pose (I J : Type) where
  R : I → M3
  C : I → V3
  X : J → V3
  rot : ∀ i, Proper (R i)

inductive Atom (I J : Type)
  | rot (i : I) (r c : Fin 3)
  | cam (i : I) (r : Fin 3)
  | obj (j : J) (r : Fin 3)

def variableAt : Atom I J → Pose I J → ℝ
  | .rot i r c => fun s => s.R i r c
  | .cam i r => fun s => s.C i r
  | .obj j r => fun s => s.X j r

/-- The real coordinate ring of the pose variety as polynomial
    functions of its matrix entries, centers and landmarks. -/
def base (I J : Type) := Algebra.adjoin ℝ (Set.range (variableAt (I := I) (J := J)))

def var (a : Atom I J) : base I J :=
  ⟨variableAt a,Algebra.subset_adjoin (Set.mem_range_self _)⟩

def coordinates (c : E → I) (j : E → J) (e : E) (k : Fin 3) : base I J :=
  ∑ r : Fin 3, var (.rot (c e) r k) * (var (.obj (j e) r) - var (.cam (c e) r))

theorem exact_coordinate (c : E → I) (j : E → J) (e : E) (k : Fin 3) (s : Pose I J) :
    evaluate (base I J) s (coordinates c j e k) =
      ((s.R (c e))ᵀ *ᵥ (s.X (j e) - s.C (c e))) k := by
  rw [coordinates,map_sum]
  rfl

def move (s : Pose I J) (t : ℝ) : Pose I J :=
  ⟨s.R,fun i k => -s.R i k 2 + t*(s.C i k + s.R i k 2),fun j k => t*s.X j k,s.rot⟩

theorem end_move (s : Pose I J) : move s 1 = s := by
  simp [move]

theorem start_move (c : E → I) (j : E → J) (s : Pose I J) :
    visible (coordinates c j) (evaluate (base I J) (move s 0)) := by
  intro e
  rw [exact_coordinate]
  simpa [move,Matrix.mul_apply,mulVec,dotProduct] using
    (show (0:ℝ) < ((s.R (c e))ᵀ * s.R (c e)) 2 2 by rw [(s.rot (c e)).1]; simp)

theorem along_move (b : base I J) (s : Pose I J) :
    AnalyticOnNhd ℝ (fun t => (b : Pose I J → ℝ) (move s t)) univ := by
  obtain ⟨b,hb⟩ := b
  change AnalyticOnNhd ℝ (fun t => b (move s t)) univ
  induction hb using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨v,rfl⟩ := ha
    intro t _
    cases v with
    | rot => exact analyticAt_const
    | cam => exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    | obj => exact analyticAt_id.mul analyticAt_const
  | algebraMap => exact fun _ _ => analyticAt_const
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb

theorem dense [Fintype E] (c : E → I) (j : E → J) (a : Coord (coordinates c j))
    (ha : ∀ s, visible (coordinates c j) (evaluate (base I J) s) →
      ∀ f : Coord (coordinates c j) →+* ℝ,
        (∀ b, f (coeff (coordinates c j) b) = evaluate (base I J) s b) → f a = 0) :
    a = 0 :=
  dense_lift _ _ (positive_density _ _ move end_move (start_move c j) along_move) a ha

end OSG.DepthRing
