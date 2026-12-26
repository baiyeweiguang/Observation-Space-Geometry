import OSGFull.RefRankRegularity
open Matrix ObsGeom Filter Set
open scoped Topology
noncomputable section
namespace OSG.RefRank
variable {K P : Type}
abbrev Samples (K P : Type) := Params K × Data K P

def axisRay (s : Scene K P) (a : P) (i : K) (p : Samples K P) :=
  (cameraRot s p.1 i)ᵀ *ᵥ
    ![p.2 (a,i,0) + projection (sight s a i) 0,p.2 (a,i,1) + projection (sight s a i) 1,1]

def wedge (s : Scene K P) (a : P) (i j : K) (p : Samples K P) :=
  axisRay s a i p ⨯₃ axisRay s a j p

def intersect (s : Scene K P) (a : P) (i j : K) (k : Axis) (p : Samples K P) :=
  let t := ((cameraCenter s p.1 j - cameraCenter s p.1 i) ⨯₃ axisRay s a j p) k /
    wedge s a i j p k
  t • axisRay s a i p + cameraCenter s p.1 i

variable {s : Scene K P} {x : Params K} {Z : Points P}

theorem depth_axis (h : valid s x Z) (a : P) (i : K) :
    cameraVector s x i (fun k => Z (a,k)) 2 • axisRay s a i (x,errors s x Z) =
    (fun k => Z (a,k)) - cameraCenter s x i := by
  let q := cameraVector s x i (fun k => Z (a,k))
  have hn : q 2 ≠ 0 := (h a i).ne'
  have he : q 2 • ![projection q 0,projection q 1,1] = q := by
    funext k
    fin_cases k <;> simp [projection,mul_div_cancel₀ _ hn]
  unfold axisRay
  simp only [errors,residual,sub_add_cancel]
  rw [← mulVec_smul,he]
  exact (show (cameraRot s x i)ᵀ *ᵥ q = _ from by
    rw [show q = cameraRot s x i *ᵥ ((fun k => Z (a,k)) - cameraCenter s x i) from rfl,
      mulVec_mulVec,(camera_proper s x i).1,one_mulVec])

theorem intersect_exact (h : valid s x Z) (a : P) (i j : K) (k : Axis)
    (hn : wedge s a i j (x,errors s x Z) k ≠ 0) :
    intersect s a i j k (x,errors s x Z) = fun l => Z (a,l) := by
  let p : Samples K P := (x,errors s x Z)
  let d := fun i => cameraVector s x i (fun k => Z (a,k)) 2
  have e : cameraCenter s x j - cameraCenter s x i =
      d i • axisRay s a i p - d j • axisRay s a j p := by
    unfold d p
    rw [depth_axis h,depth_axis h]
    abel
  have he : (cameraCenter s x j - cameraCenter s x i) ⨯₃ axisRay s a j p =
      d i • wedge s a i j p := by
    rw [e,map_sub,map_smul,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,cross_self,smul_zero,sub_zero]
    rfl
  unfold intersect
  dsimp only
  rw [he,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  unfold d
  rw [depth_axis h,sub_add_cancel]

theorem wedge_ne (hs : visible s) (a : P) (i j : K)
    (ht : (s.2.2 a - s.2.1 i) ⨯₃ (s.2.2 a - s.2.1 j) ≠ 0) :
    ∃ k, wedge s a i j 0 k ≠ 0 := by
  by_contra! h
  have hz : axisRay s a i 0 ⨯₃ axisRay s a j 0 = 0 := funext h
  have hv (l : K) : sight s a l 2 • axisRay s a l 0 = s.2.2 a - s.2.1 l := by
    have he := depth_axis (valid_origin hs) a l
    rw [errors_origin,center_origin] at he
    rw [← vector_origin]
    exact he
  apply ht
  rw [← hv i,← hv j,map_smul,map_smul,LinearMap.smul_apply,hz,smul_zero,smul_zero]

end OSG.RefRank
