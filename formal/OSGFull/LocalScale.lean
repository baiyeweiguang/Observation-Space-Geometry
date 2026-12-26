import OSGFull.LocalDifferential
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily

def castQ (p : Quad ℤ) : Cloud := fun i k => (p i k : ℝ)

theorem castShapeDiff (p v : Quad ℤ) (l : Fin 6) :
    ((shapeDiff p v l : ℤ) : ℝ) = shapeDiff (castQ p) (castQ v) l := by
  fin_cases l <;> simp [shapeDiff,castQ,scalar3,cross_apply]

def factor (l : Fin 6) : ℝ := if l = 5 then 64 else 16

set_option maxHeartbeats 1500000 in
theorem scaleShapeDiff (p v : Cloud) (l : Fin 6) :
    shapeDiff ((4:ℝ) • p) ((4:ℝ) • v) l = factor l * shapeDiff p v l := by
  have hd (α β : ℝ) (x y : V3) :
      scalar3 (α • x) (β • y) = α * β * scalar3 x y := by
    simp [scalar3]
    ring
  have hc (x y : V3) : ((4:ℝ) • x) ⨯₃ ((4:ℝ) • y) = (16:ℝ) • (x ⨯₃ y) := by
    funext k
    fin_cases k <;> simp [cross_apply] <;> ring
  simp only [shapeDiff,Pi.smul_apply,← smul_sub,hc,← smul_add,hd]
  unfold factor
  fin_cases l <;> (first | rw [if_neg (by decide)] | rw [if_pos (by decide)]) <;> simp <;> ring


theorem castPoint (j : Point Unit) (k : Fin 3) : (pointZ j k : ℝ) = 4 * P witness j k := by
  rcases j with j|⟨⟩
  · fin_cases j <;> fin_cases k <;> norm_num [pointZ,P,witness]
  · fin_cases k <;> norm_num [pointZ,P,witness]

theorem castShift (j : Camera Unit) (k : Fin 3) : (shiftZ j k : ℝ) = 4 * T witness j k := by
  rcases j with j|⟨⟩
  · fin_cases j <;> fin_cases k <;> norm_num [shiftZ,T,witness]
  · fin_cases k <;> norm_num [shiftZ,T,witness]

def atTile (r : Row Unit Unit) : Pixel × Depth :=
  (read r (picture (samples witness)),crop r (logZ (samples witness)))

theorem castScene (r : Row Unit Unit) (i : Fin 3) :
    castQ (sceneZ r i) = (4:ℝ) • cloud (atTile r) i := by
  funext j k
  rw [Pi.smul_apply,show cloud (atTile r) i j = _ from lift_sample visible_witness.2.2.1 r i j]
  change ((pointZ (pointLabel r.1 r.2 j) k + shiftZ (cameraLabel r.1 r.2 i) k : ℤ) : ℝ) =
    4 * (((1 : M3) *ᵥ P witness (pointLabel r.1 r.2 j) + T witness (cameraLabel r.1 r.2 i)) k)
  rw [Int.cast_add,castPoint,castShift,one_mulVec,Pi.add_apply,mul_add]

def direction (g : Block) (t : Fin (width g)) (c : Aux g) : Pixel × Depth :=
  let u : Aux g → ℝ := Pi.single c 1
  (read ⟨g,t⟩ (put g u),fun s => u (t,s))

theorem castImpulse (g : Block) (t : Fin (width g)) (c : Aux g) (u : Index) (k : Fin 2) :
    (impulse g t c u k : ℝ) = (direction g t c).1 u k := by
  have he : put g (Pi.single c 1) = ((Pi.single c 1 : Aux g → ℝ) (c.1,(0,0))) • column ⟨g,c.1⟩ := by
    unfold put
    apply Finset.sum_eq_single c.1
    · intro j _ hj
      rw [Pi.single_eq_of_ne (show (j,(0,0)) ≠ c from fun h => hj (congrArg Prod.fst h)),
        zero_smul]
    · simp
  change _ = put g (Pi.single c 1) (tile ⟨g,t⟩ u k)
  rw [he]
  rcases c with ⟨s,v⟩
  simp only [impulse,Pi.smul_apply,smul_eq_mul,column,Pi.single_apply,Prod.mk.injEq,
    Int.cast_ite,Int.cast_one,Int.cast_zero]
  by_cases hv : v = (0,0)
  · subst v
    simp
  · simp [hv,Ne.symm hv]

theorem castMove (g : Block) (t : Fin (width g)) (c : Aux g) (i : Fin 3) :
    castQ (moveZ g t c i) = (4:ℝ) • velocity (atTile ⟨g,t⟩) (direction g t c) i := by
  funext j k
  have hp (d) : (sceneZ ⟨g,t⟩ i j d : ℝ) = 4 * cloud (atTile ⟨g,t⟩) i j d :=
    congrFun (congrFun (castScene ⟨g,t⟩ i) j) d
  have hw : (direction g t c).2 (i,j) = if (t,i,j) = c then 1 else 0 := by
    simp [direction,Pi.single_apply]
  fin_cases k <;> simp only [castQ,moveZ,velocity,Pi.smul_apply,smul_eq_mul,Pi.add_apply,hw,
    ite_apply,Pi.zero_apply,Int.cast_add,Int.cast_mul,Int.cast_ite,Int.cast_zero] <;>
    simp [hp,castImpulse] <;> split_ifs <;> ring

end OSG.LocalFamily
