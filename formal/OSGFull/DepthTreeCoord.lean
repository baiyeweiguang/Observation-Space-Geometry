import OSGFull.DepthTreeAssemble
import OSGFull.DepthElimination
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

variable {B I J E L K : Type} [CommRing B] [Algebra ℝ B]
abbrev localCoord (N : Network I J E L K) := coordinates N.cam N.obj
abbrev LocalRing (N : Network I J E L K) := Coord (localCoord N)

def includeBase (N : Network I J E L K) : base I J →ₐ[ℝ] LocalRing N :=
  { coeff (localCoord N) with commutes' := fun _ => rfl }

def readR (f : base I J →ₐ[ℝ] B) (i : I) : Mat3 B :=
  Matrix.of (fun r c => f (var (.rot i r c)))

theorem readR_orth (f : base I J →ₐ[ℝ] B) (i : I) :
    (readR f i)ᵀ * readR f i=1 := by
  ext j k
  have h : ∑ r : Fin 3, var (.rot i r j) * var (.rot i r k) =
      (if j=k then 1 else 0 : base I J) := by
    apply Subtype.ext
    funext s
    have he := congrArg (fun M => M j k) (s.rot i).1
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] at he
    by_cases hj : j=k <;> simpa [Fin.sum_univ_succ,var,variableAt,hj] using he
  have he := congrArg f h
  simpa [readR,Matrix.mul_apply,Matrix.one_apply,apply_ite] using he

theorem readR_det (f : base I J →ₐ[ℝ] B) (i : I) : (readR f i).det=1 := by
  let R : Mat3 (base I J) := Matrix.of fun r c => var (.rot i r c)
  have h : R.det=1 := by
    apply Subtype.ext
    funext s
    have he := (s.rot i).2
    simp [Matrix.det_fin_three,R,var,variableAt] at he ⊢
    exact he
  rw [Matrix.det_fin_three] at h
  simpa [Matrix.det_fin_three,readR,R] using congrArg f h

def generic (N : Network I J E L K) : Pack I J E (LocalRing N) where
  R := readR (includeBase N)
  C := fun i j => includeBase N (var (.cam i j))
  X := fun i j => includeBase N (var (.obj i j))
  s := fun e => gen (localCoord N) (e,none)
  r := fun e => gen (localCoord N) (e,some none)
  u := fun e k => gen (localCoord N) (e,some (some k))

theorem generic_coord (N : Network I J E L K) (e : E) (k : Fin 3) :
    (((generic N).R (N.cam e))ᵀ).mulVec ((generic N).X (N.obj e) - (generic N).C (N.cam e)) k =
      includeBase N (localCoord N e k) := by
  simp [readR,generic,localCoord,coordinates,mulVec,dotProduct]

theorem generic_ok (N : Network I J E L K) : Consistent N (generic N) := by
  refine ⟨fun i => ⟨readR_orth _ i,readR_det _ i⟩,fun e => ⟨?_,?_⟩⟩
  · change gen (localCoord N) (e,none) * gen (localCoord N) (e,some none)=1
    rw [depth,pinhole,num,map_one]
  funext k
  rw [generic_coord]
  change _ = (generic N).s e * bearing ((generic N).u e) k
  have h (v : Fin 2) : includeBase N (localCoord N e v.castSucc) =
      (generic N).s e * (generic N).u e v := by
    change coeff (localCoord N) _ =
      gen (localCoord N) (e,none) * gen (localCoord N) (e,some (some v))
    rw [depth,pinhole,num]
  fin_cases k
  · exact h 0
  · exact h 1
  · change coeff (localCoord N) (localCoord N e 2) = gen (localCoord N) (e,none)*1
    rw [mul_one,depth]

def universal (N : Network I J E L K) := assemble N (generic N)
theorem universal_valid (N : Network I J E L K) : Valid N (universal N) :=
  (generic_ok N).valid

end OSG.DepthTree
