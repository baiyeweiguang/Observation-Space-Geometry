import OSGFull.RefRankRows
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq P] [DecidableEq K]
  {s : Scene K P} {u : Params K} {z : Params K → Points P} {i : K} {r : PairData P}

def weights (s : Scene K P) (u : Params K) (z : Params K → Points P) (i : K) (t : ℝ) :
    Matrix (P × Axis) (P × Axis) ℝ := Matrix.of fun p =>
  ![onlyPoint p.1 (eyeShift s p.1 i 0),
    onlyPoint p.1 (eyeShift s p.1 i 1),
    t⁻¹ • onlyPoint p.1 (rayAt s (along 0 u t) (z (along 0 u t)) p.1 i)] p.2

def normalized (s : Scene K P) (u : Params K) (z : Params K → Points P) (i : K) (t : ℝ) :=
  weights s u z i t * mixedLeft s (along 0 u t) (z (along 0 u t)) i

theorem normalized_entry (s : Scene K P) (u : Params K) (z : Params K → Points P)
    (i : K) (t : ℝ) (p : P × Axis) (d : DOF) :
    normalized s u z i t p d =
      second (joint s) (along 0 u t,z (along 0 u t))
        (0,weights s u z i t p) (basisVector i d,0) := by
  rw [mixedLeft_pair,dotProduct_comm]
  rfl

theorem normalized_last (s : Scene K P) (u : Params K) (z : Params K → Points P)
    (i : K) (t : ℝ) (a : P) (d : DOF)
    (ht : valid s (along 0 u t) (z (along 0 u t))) :
    normalized s u z i t (a,2) d =
      -(∑ k, t⁻¹ * errors s (along 0 u t) (z (along 0 u t)) (a,i,k) *
        pointJac s (along 0 u t) (z (along 0 u t)) a i (raySpeed s i d) k) := by
  let x := along 0 u t
  let v := onlyPoint a (rayAt s x (z x) a i)
  have hw : ((0 : Params K),weights s u z i t (a,2)) = t⁻¹ • ((0 : Params K),v) := by
    rw [Prod.smul_mk,smul_zero]
    rfl
  rw [normalized_entry,hw,second,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hh := radial ht a i d
  unfold second at hh
  rw [hh,rayGradient,mul_neg,Finset.mul_sum]
  simp only [mul_assoc]

theorem normalized_limit (hs : visible s)
    (ht : Tendsto (fun t => (along 0 u t,z (along 0 u t))) (𝓝[≠] 0) (𝓝 (0,initial s)))
    (hr : ∀ a k, Tendsto (fun t => t⁻¹ * errors s (along 0 u t)
      (z (along 0 u t)) (a,i,k)) (𝓝[≠] 0) (𝓝 (r (a,k)))) (p : P × Axis) (d : DOF) :
    Tendsto (fun t => normalized s u z i t p d) (𝓝[≠] 0) (𝓝 (augmentedAt s i r p d)) := by
  rcases p with ⟨a,b⟩
  have hh (k : Fin 2) : Tendsto (fun t => second (joint s)
      (along 0 u t,z (along 0 u t)) (0,onlyPoint a (eyeShift s a i k)) (basisVector i d,0))
      (𝓝[≠] 0) (𝓝 (rayMotion (sight s a i) k d)) := by
    rw [← eye_initial hs a i d k]
    exact (second_continuous hs _ _).tendsto.comp ht
  fin_cases b
  · simp only [normalized_entry]
    exact hh 0
  · simp only [normalized_entry]
    exact hh 1
  · change Tendsto (fun t => normalized s u z i t (a,2) d) (𝓝[≠] 0)
      (𝓝 (radialRow (sight s a i) (fun j => r (a,j)) d))
    rw [← radial_initial s a i d r]
    have hg (k : Fin 2) := (hr a k).mul
      ((jac_continuous (valid_origin hs) a i (raySpeed s i d) k).tendsto.comp ht)
    rw [Fin.sum_univ_two]
    apply ((hg 0).add (hg 1)).neg.congr'
    filter_upwards [ht.eventually (valid_near hs)] with t hv
    rw [normalized_last s u z i t a d hv,Fin.sum_univ_two]
    rfl

end OSG.RefRank
