import OSGFull.ProbeVisibility
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def yaw (c s : ℝ) : M3 := !![c,0,-s;0,1,0;s,0,c]

theorem yaw_proper {c s : ℝ} (h : c^2 + s^2 = 1) : Proper (yaw c s) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [yaw,Matrix.mul_apply,Fin.sum_univ_three] <;>
      linarith
  · simp [yaw,Matrix.det_fin_three]
    linarith

def frontAxis (t : ℝ) := yaw ((1-t^2)/(1+t^2)) (2*t/(1+t^2))

theorem front_proper (t : ℝ) : Proper (frontAxis t) := by
  apply yaw_proper
  have h : (1+t^2) ≠ 0 := by positivity
  field_simp
  ring

def readAngle (v : V3) := v 0 / (1+v 2)

theorem angle_exact (t : ℝ) : readAngle (frontAxis t 2) = t := by
  change (2*t/(1+t^2))/(1+(1-t^2)/(1+t^2)) = t
  have h : (1+t^2) ≠ 0 := by positivity
  have hh : 1+(1-t^2)/(1+t^2) ≠ 0 := by
    intro h0
    field_simp at h0
    linarith
  field_simp
  ring

variable {C P : Type}

def other (a b : Camera) (i : Bool) := if i then b else a

structure References (K : C → Camera) (L : P → V3) (a b : Camera) : Prop where
  ha : Proper a.1
  hb : Proper b.1
  rotation : b.1 = a.1
  baseline : view a b.2 = ![1,0,0]
  avoids : ∀ j, axis a ≠ -axis (K j)
  centers : ∀ j i, 0 < view (other a b i) (K j).2 2
  landmarks : ∀ k i, 0 < view (other a b i) (L k) 2

theorem references_exist [Finite C] [Finite P] (K : C → Camera) (L : P → V3) :
    ∃ a b, References K L a b := by
  obtain ⟨t,ht⟩ := (Set.finite_range fun j => readAngle (-axis (K j))).exists_notMem
  let V := frontAxis t
  have hv : Proper V := front_proper t
  let pts : C ⊕ P → V3 := Sum.elim (fun j => (K j).2) L
  obtain ⟨D,hD⟩ := (Set.finite_range fun i => -(V 2 ⬝ᵥ pts i)).bddAbove
  let a : Camera := (V, (-(D+1)) • V 2)
  let b : Camera := (V, Vᵀ *ᵥ ![1,0,0] + a.2)
  have hbase : view a b.2 = ![1,0,0] := by
    change V *ᵥ (Vᵀ *ᵥ ![1,0,0] + a.2 - a.2) = _
    rw [add_sub_cancel_right,mulVec_mulVec,Matrix.mul_eq_one_comm.mp hv.1,one_mulVec]
  have hfront (i : C ⊕ P) : 0 < view a (pts i) 2 := by
    change 0 < V 2 ⬝ᵥ (pts i - (-(D+1)) • V 2)
    have hn : V 2 ⬝ᵥ V 2 = 1 := axis_one (a := a) hv
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hn]
    linarith [show -(V 2 ⬝ᵥ pts i) ≤ D from hD ⟨i,rfl⟩]
  have hf (i : C ⊕ P) (j : Bool) : 0 < view (other a b j) (pts i) 2 := by
    cases j
    · exact hfront i
    · have he : view b (pts i) = view a (pts i) - view a b.2 := by
        change V *ᵥ (pts i-b.2) = V *ᵥ (pts i-a.2) - V *ᵥ (b.2-a.2)
        rw [← mulVec_sub,sub_sub_sub_cancel_right]
      change 0 < view b (pts i) 2
      rw [he,hbase,Pi.sub_apply,show (![1,0,0] : V3) 2 = 0 by rfl,sub_zero]
      exact hfront i
  refine ⟨a,b,hv,hv,rfl,hbase,fun j he => ?_,fun j => hf (.inl j),fun k => hf (.inr k)⟩
  apply ht
  exact ⟨j,(congrArg readAngle he.symm).trans (angle_exact t)⟩

end OSG.Probe
