import OSGFull.QuatMap
import OSGFull.PackingRegions
open Matrix ObsGeom OSG.Packing OSG.Oblique
noncomputable section
namespace OSG.Quat
structure Rig where
  n : V3
  m : V3
  T : V3
  A : M3
  B : M3

abbrev Pair := V3 × V3
def Rig.swap (s : Rig) : Rig := ⟨s.m,s.n,-s.T,s.B,s.A⟩
def scene (s : Rig) (p : Pair) : Scene := ⟨s.n,s.m,s.A *ᵥ p.1,s.B *ᵥ p.2,s.T⟩
def obs (s : Rig) := scene s 0
def prior (s : Rig) (d : Bool) := if d then s.swap else s
def points (p : Pair) (d : Bool) := if d then p.swap else p
def gate (c : Atlas) (d : Bool) := if d then c.2.2.2 else c.2.2.1
def weight (c : Atlas) (d : Bool) (s : Rig) :=
  if gate c d then y (obs (prior s d)) ^2 else 1
def multiplier (c : Atlas) (d k : Bool) (s : Rig) :=
  (if k then 1 else weight c d s) * weight c (!d) s

abbrev I := Fin 4 ⊕ Fin 4 × Fin 3
abbrev W := I → ℝ
def basis (s : Rig) (k : Bool) : W :=
  let X := x (obs s)
  let Y := y (obs s)
  let V := v (obs s)
  let R : Fin 4 → V3 := ![s.Bᵀ *ᵥ s.n,s.Aᵀ *ᵥ s.m,
    s.Aᵀ *ᵥ (s.n ⨯₃ s.m),s.Bᵀ *ᵥ (s.n ⨯₃ s.m)]
  Sum.elim ![1,X,Y,V] (fun ij => (if k then Y else 1)*R ij.1 ij.2)
def coeff (u : Fin 4 → ℝ) (j : Fin 4) (p : V3) : W :=
  Sum.elim u (fun ij => if ij.1=j then p ij.2 else 0)
def forms (k : Bool) (p : Pair) (z : ℝ × ℝ) : Fin 3 → W :=
  let r := z.1
  let t := z.2
  let L := if k then r*t-1 else t
  if k then
    ![coeff ![0,L,-r,0] 0 p.2,coeff ![0,0,t,0] 1 (-p.1),
      coeff ![0,0,0,L] 2 ((-r) • p.1) + coeff 0 3 p.2]
  else
    ![coeff ![-r,L,0,0] 0 p.2,coeff ![1/r,0,t/r,0] 1 (-p.1),
      coeff ![0,0,0,L] 2 ((-r) • p.1) + coeff 0 3 p.2]

theorem pair_eval (s : Rig) (k : Bool) (u : Fin 4 → ℝ) (j : Fin 4) (p : V3) :
    coeff u j p ⬝ᵥ basis s k =
    u 0 + u 1*x (obs s)+u 2*y (obs s)+u 3*v (obs s) +
    (if k then y (obs s) else 1)*(
      ![s.n ⬝ᵥ s.B *ᵥ p,s.m ⬝ᵥ s.A *ᵥ p,
        (s.n ⨯₃ s.m) ⬝ᵥ s.A *ᵥ p,(s.n ⨯₃ s.m) ⬝ᵥ s.B *ᵥ p] j) := by
  have ea (U : M3) (v : V3) : v ⬝ᵥ U *ᵥ p = (Uᵀ *ᵥ v) ⬝ᵥ p := by
    rw [dotProduct_mulVec,← mulVec_transpose]
  let R : Fin 4 → V3 := ![s.Bᵀ *ᵥ s.n,s.Aᵀ *ᵥ s.m,
    s.Aᵀ *ᵥ (s.n ⨯₃ s.m),s.Bᵀ *ᵥ (s.n ⨯₃ s.m)]
  have hb (g : Fin 4 × Fin 3 → ℝ) :
      (∑ ij : Fin 4 × Fin 3, (if ij.1=j then p ij.2 else 0)*g ij) =
        ∑ l, p l * g (j,l) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [ite_mul]
  rw [dotProduct,Fintype.sum_sum_type]
  change (∑ i, u i * (![1,x (obs s),y (obs s),v (obs s)] : Fin 4 → ℝ) i) +
    (∑ ij : Fin 4 × Fin 3, (if ij.1 = j then p ij.2 else 0) *
     ((if k then y (obs s) else 1)*R ij.1 ij.2)) = _
  rw [hb (fun ij => (if k then y (obs s) else 1)*R ij.1 ij.2)]
  have he : ![s.n ⬝ᵥ s.B *ᵥ p,s.m ⬝ᵥ s.A *ᵥ p,
        (s.n ⨯₃ s.m) ⬝ᵥ s.A *ᵥ p,(s.n ⨯₃ s.m) ⬝ᵥ s.B *ᵥ p] j = R j ⬝ᵥ p := by
    fin_cases j <;> exact ea _ _
  rw [he,dotProduct,Finset.mul_sum]
  congr 1
  · simp [Fin.sum_univ_succ];ring
  · exact Finset.sum_congr rfl fun i _ => by ring

def num (s : Scene) (k : Bool) (z : ℝ × ℝ) :=
  (if k then rcSmall else rcLoss) z.1 z.2 (x s) (y s) (v s) (a s) (b s) (c s) (e s)

set_option maxHeartbeats 800000 in
theorem formula (s : Rig) (p : Pair) (k : Bool) (z : ℝ × ℝ) :
    let u := forms k p z
    let b := basis s k
    (u 0 ⬝ᵥ b)^2+(u 1 ⬝ᵥ b)^2+(u 2 ⬝ᵥ b)^2/(1+z.1^2) = num (scene s p) k z := by
  cases k <;>
    simp [num,forms,add_dotProduct,pair_eval,rcLoss,rcSmall,a,b,c,e,x,y,v,obs,scene,
      Matrix.mulVec_smul,dotProduct_smul,Matrix.mulVec_neg,dotProduct_neg] <;> ring
end OSG.Quat
