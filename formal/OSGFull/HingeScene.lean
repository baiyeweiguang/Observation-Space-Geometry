import ObsGeom.BoundaryHinge
import ObsGeom.BoundaryOpen
import ObsGeom.BalancedWitness
import Mathlib.Topology.Instances.Matrix
noncomputable section
open ObsGeom Matrix Set Filter
open scoped Topology
namespace OSG.Hinge

abbrev B := (M3 × V3) × (M3 × V3)
def atPose (s : ℝ) : B := ((1,0),(1,![s,0,1]))

structure Track where
  p : V3
  z : ℝ
  w : ℝ
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def legal (b : B) (q : Track) : Prop :=
  Proper b.1.1 ∧ Proper b.2.1 ∧ 0 < q.z ∧ 0 < q.w ∧
  b.1.1 *ᵥ (q.p-b.1.2) = q.z • (![q.x,q.y,1] : V3) ∧
  b.2.1 *ᵥ (q.p-b.2.2) = q.w • (![q.u,q.v,1] : V3)

def cost (a : ℝ) (q : Track) :=
  (q.x-a)^2 + q.y^2 + (q.u-(a+2))^2 + q.v^2

def value (s a : ℝ) := (max (s-a) 0)^2

theorem realize (s a l x : ℝ) (hl : 1 < l) :
    ∃ q, legal (atPose s) q ∧ cost a q = bhErr (s-a) l x := by
  let z := l/(l-1)
  obtain ⟨hz,hr⟩ := bh_depth hl
  have hw : (z-1)*(s+l*x) = z*(s+x)-s := (bh_ray hz).mpr (by rw [hr];ring)
  refine ⟨⟨![z*(s+x),0,z],z,z-1,s+x,0,s+l*x,0⟩,?_,?_⟩
  · simp only [legal,atPose,one_mulVec,sub_zero]
    refine ⟨by simp [Proper],by simp [Proper],by change 0 < l/(l-1); linarith,
      sub_pos.mpr hz,?_,?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [hw]
  · dsimp [cost,bhErr];ring

theorem horizontal {s a : ℝ} {q : Track} (h : legal (atPose s) q) :
    ∃ l, 1 < l ∧ bhErr (s-a) l (q.x-s) ≤ cost a q := by
  simp only [legal,atPose,one_mulVec,sub_zero] at h
  obtain ⟨_,_,_,hw,e,f⟩ := h
  have ez : q.p 2 = q.z := by simpa using congrFun e 2
  have ex : q.p 0 = q.z*q.x := by simpa using congrFun e 0
  have ew : q.p 2 - 1 = q.w := by simpa using congrFun f 2
  have eu : q.p 0 - s = q.w*q.u := by simpa using congrFun f 0
  have hz : 1 < q.z := by linarith
  have eq : q.w = q.z-1 := by linarith
  rw [ex,eq] at eu
  have H := (bh_ray hz).mp eu.symm
  refine ⟨_,(bh_depth hz).1,?_⟩
  rw [bhErr,← H,cost]
  linarith [sq_nonneg q.y,sq_nonneg q.v]

theorem lower {s a : ℝ} {q : Track} (hs : s-a ≤ 1) (h : legal (atPose s) q) :
    value s a ≤ cost a q ∧ (cost a q = value s a → s < a) := by
  rcases lt_or_ge s a with hsa|hsa
  · simp only [value,max_eq_right (sub_nonpos.mpr hsa.le),zero_pow (by decide : 2 ≠ 0)]
    exact ⟨by unfold cost; positivity,fun _ => hsa⟩
  obtain ⟨l,hl,hq⟩ := horizontal (a := a) h
  have hi := (bh_strict (sub_nonneg.mpr hsa) hs hl _).trans_le hq
  rw [value,max_eq_left (sub_nonneg.mpr hsa)]
  exact ⟨hi.le,fun h' => (hi.ne' h').elim⟩

theorem exact_iff {s a : ℝ} (hs : s-a ≤ 1) :
    (∃ q, legal (atPose s) q ∧ cost a q = value s a) ↔ s < a := by
  constructor
  · rintro ⟨q,hq,e⟩; exact (lower hs hq).2 e
  · intro h
    obtain ⟨l,x,hl,hx⟩ := bh_free (sub_neg.mpr h)
    obtain ⟨q,hq,he⟩ := realize s a l x hl
    exact ⟨q,hq,by rw [he,hx,value,max_eq_right (sub_nonpos.mpr h.le),zero_pow (by decide : 2 ≠ 0)]⟩

end OSG.Hinge
