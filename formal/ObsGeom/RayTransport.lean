import ObsGeom.FrameCone
import Mathlib.Tactic.FieldSimp
/-! Similarities with an explicit scale and orientation. A transition acts
from the second observation to the first observation. -/
noncomputable section
namespace ObsGeom
open Matrix

structure RayChart where
  scale : ℝ
  rot : M3
  shift : V3
  hp : 0 < scale
  hr : Proper rot

namespace RayChart
def act (a : RayChart) (v : V3) : V3 := a.scale • (a.rot *ᵥ v) + a.shift
def link (a b : RayChart) : RayChart where
  scale := b.scale / a.scale
  rot := a.rotᵀ * b.rot
  shift := a.scale⁻¹ • (a.rotᵀ *ᵥ (b.shift - a.shift))
  hp := div_pos b.hp a.hp
  hr := proper_product (proper_transpose a.hr) b.hr

def joins (a b g : RayChart) : Prop :=
  b.scale = a.scale * g.scale ∧ b.rot = a.rot * g.rot ∧ b.shift = a.act g.shift

theorem chart_injective (a : RayChart) : Function.Injective a.act := by
  intro v w h
  have h₁ := add_right_cancel (show a.scale • (a.rot *ᵥ v) + a.shift =
      a.scale • (a.rot *ᵥ w) + a.shift from h)
  have h₂ := smul_right_injective (V3) a.hp.ne' h₁
  have h₃ := congrArg (fun y => a.rotᵀ *ᵥ y) h₂
  simpa only [mulVec_mulVec, a.hr.1,one_mulVec] using h₃

theorem link_joins (a b : RayChart) : joins a b (a.link b) := by
  have h := (proper_transpose a.hr).1
  rw [transpose_transpose] at h
  refine ⟨(mul_div_cancel₀ _ a.hp.ne').symm, ?_, ?_⟩
  · simp only [link,← Matrix.mul_assoc,h, Matrix.one_mul]
  · simp only [act,link,mulVec_smul,mulVec_mulVec,h,one_mulVec,
      smul_smul,mul_inv_cancel₀ a.hp.ne',one_smul,sub_add_cancel]

theorem joins_action {a b g : RayChart} (h : joins a b g) (x : V3) :
    b.act x = a.act (g.act x) := by
  unfold act
  rw [h.1,h.2.1,h.2.2,act,mulVec_add,mulVec_smul,mulVec_mulVec,smul_add,smul_smul,add_assoc]

theorem joins_cam {a b g : RayChart} (h : joins a b g) :
    (g.rot = 1 ∧ g.shift = 0) ↔ a.rot = b.rot ∧ a.shift = b.shift := by
  constructor
  · rintro ⟨hr,ht⟩
    simp only [h.2.1,h.2.2,hr,ht,act,mulVec_zero,smul_zero,zero_add,Matrix.mul_one,and_self]
  · rintro ⟨hr,ht⟩
    constructor
    · have he := congrArg (fun r => a.rotᵀ * r) (hr.trans h.2.1)
      simpa only [← Matrix.mul_assoc, a.hr.1, Matrix.one_mul] using he.symm
    · apply chart_injective a
      rw [← h.2.2,← ht]
      simp [act]

theorem joins_pt {a b g : RayChart} (h : joins a b g) (v w : V3) :
    v = g.act w ↔ a.act v = b.act w := by
  rw [joins_action h]
  exact (chart_injective a).eq_iff.symm

theorem chart_cocycle (a b c : RayChart) (v : V3) :
    (a.link b).act ((b.link c).act v) = (a.link c).act v := by
  apply chart_injective a
  rw [← joins_action (link_joins a b),← joins_action (link_joins b c),
    ← joins_action (link_joins a c)]

theorem chart_unique {a b g : RayChart} (h : joins a b g) : g = a.link b := by
  have k := link_joins a b
  have hs := mul_left_cancel₀ a.hp.ne' (h.1.symm.trans k.1)
  have hr := congrArg (fun r => a.rotᵀ * r) (h.2.1.symm.trans k.2.1)
  simp only [← Matrix.mul_assoc,a.hr.1,Matrix.one_mul] at hr
  have ht := chart_injective a (h.2.2.symm.trans k.2.2)
  cases g
  cases hl : link a b
  rw [hl] at hs hr ht
  simp_all only

end RayChart
end ObsGeom
