import OSGFull.LocalChartAt
open Matrix Module OSG.Four OSG.Border Filter ObsGeom OSG.Pose
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

variable {A B : Type}

theorem extend_smul {n : ℕ} (a : V3) (x : Fin n ⊕ A → V3)
    (i : Fin (n+1) ⊕ A) (t : ℝ) :
    extendBy (t • a) (t • x) i = t • extendBy a x i := by
  rcases i with i|i
  · cases i using Fin.cases <;> simp [extendBy]
  · rfl

theorem extend_zero_smul {n : ℕ} (x : Fin n ⊕ A → V3)
    (i : Fin (n+1) ⊕ A) (t : ℝ) :
    extendBy 0 (t • x) i = t • extendBy 0 x i := by
  simpa using extend_smul 0 x i t

theorem planar_smul (u : Fin 2 → ℝ) (t : ℝ) : planar (t • u) = t • planar u := by
  funext k
  fin_cases k <;> simp [planar]

def chartVelocity (s : Model A B) (v : Params A B) : Model A B :=
  (fun i j k => (skew (extendBy 0 v.1 i) * R s i) j k,
   extendBy 0 v.2.1, extendBy (planar v.2.2.1) v.2.2.2)

theorem chartVelocity_zero {s : Model A B} (hc : calibrated s) (v : Params A B)
    (hv : chartVelocity s v = 0) : v = 0 := by
  have hw (i : FreeCamera A) : skew (v.1 i) * R s (afterFirst i) = 0 := by
    have e := congrArg (fun a : Model A B => R a (afterFirst i)) hv
    change skew (extendBy 0 v.1 (afterFirst i)) * R s (afterFirst i) = 0 at e
    rwa [extend_after] at e
  have ht (i : FreeCamera A) : v.2.1 i = 0 := by
    have e := congrArg (fun a : Model A B => T a (afterFirst i)) hv
    change extendBy 0 v.2.1 (afterFirst i) = 0 at e
    rwa [extend_after] at e
  have hp (i : FreePoint B) : v.2.2.2 i = 0 := by
    have e := congrArg (fun a : Model A B => P a (afterFirst i)) hv
    change extendBy (planar v.2.2.1) v.2.2.2 (afterFirst i) = 0 at e
    rwa [extend_after] at e
  refine Prod.ext ?_ (Prod.ext (funext ht) (Prod.ext ?_ (funext hp)))
  · funext i
    have h := congrArg (· * (R s (afterFirst i))ᵀ) (hw i)
    dsimp only at h
    rw [Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (hc (afterFirst i)).1,
        Matrix.mul_one,Matrix.zero_mul] at h
    funext k
    have he (l m : Fin 3) := congrFun (congrFun h l) m
    fin_cases k
    · exact he 2 1
    · exact he 0 2
    · exact he 1 0
  · have e := congrArg (fun a : Model A B => P a (.inl 0)) hv
    change planar v.2.2.1 = 0 at e
    funext k
    fin_cases k
    · exact congrFun e 0
    · exact congrFun e 1

variable [Fintype A] [Fintype B]

theorem chart_rate (s : Model A B) (v : Params A B) :
    HasDerivAt (fun t : ℝ => chartAtModel s (t • v)) (chartVelocity s v) 0 := by
  unfold chartAtModel chartVelocity
  apply HasDerivAt.prodMk
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
    simp only [Prod.smul_fst,extend_zero_smul,rot_scale]
    exact (Pose.world (R s i) 0 (extendBy 0 v.1 i) 0 0 0).1 j k
  apply HasDerivAt.prodMk
  · refine hasDerivAt_pi.mpr fun i => ?_
    simp only [Prod.smul_fst,Prod.smul_snd,extend_zero_smul]
    exact Pose.affine _ _
  · refine hasDerivAt_pi.mpr fun i => ?_
    simp only [Prod.smul_fst,Prod.smul_snd,planar_smul,extend_smul]
    exact Pose.affine _ _

theorem chart_immersive {s : Model A B} (hc : calibrated s) :
    Function.Injective (fderiv ℝ (chartAtModel s) 0) := by
  intro u v he
  have hp : HasDerivAt (fun t : ℝ => t • (u-v)) (u-v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (u-v)
  have h := ((chart_smooth s).differentiable le_rfl 0).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hp (by simp)
  rw [map_sub,he,sub_self] at h
  exact sub_eq_zero.mp (chartVelocity_zero hc _ ((chart_rate s _).unique h))

end OSG.LocalFamily
