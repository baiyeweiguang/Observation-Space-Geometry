import OSGFull.LocalDensity
import OSGFull.TrialMap
open Matrix Module OSG.Four OSG.Border Filter ObsGeom OSG.Pose
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

abbrev FreeCamera (A : Type) := Fin 2 ⊕ A
abbrev FreePoint (B : Type) := Fin 3 ⊕ B
abbrev Params (A B : Type) := (FreeCamera A → V3) × (FreeCamera A → V3) ×
  (Fin 2 → ℝ) × (FreePoint B → V3)

variable {A B : Type}

def afterFirst {n : ℕ} (i : Fin n ⊕ A) : Fin (n+1) ⊕ A :=
  Sum.map Fin.succ id i

def extendBy {n : ℕ} (a : V3) (x : Fin n ⊕ A → V3) : Fin (n+1) ⊕ A → V3 :=
  Sum.elim (Fin.cases a fun i => x (.inl i)) fun i => x (.inr i)

theorem extend_after {n : ℕ} (a : V3) (x : Fin n ⊕ A → V3) (i : Fin n ⊕ A) :
    extendBy a x (afterFirst i) = x i := by
  rcases i with i|i <;> simp [extendBy,afterFirst]

theorem extend_zero {n : ℕ} (i : Fin (n+1) ⊕ A) :
    extendBy 0 0 i = 0 := by
  rcases i with i|i
  · cases i using Fin.cases <;> simp [extendBy]
  · rfl

def planar (u : Fin 2 → ℝ) : V3 := ![u 0,u 1,0]

def chartAtModel (s : Model A B) (x : Params A B) : Model A B :=
  (fun i j k => (rot (extendBy 0 x.1 i) 1 * R s i) j k,
   fun i => T s i + extendBy 0 x.2.1 i,
   fun j => P s j + extendBy (planar x.2.2.1) x.2.2.2 j)

theorem rot_scale (v : V3) (t : ℝ) : rot (t • v) 1 = rot v t := by
  have h : Pose.left (t • v) 1 = Pose.left v t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pose.left,skew] <;> ring
  rw [rot,h,rot]

theorem no_rotation : rot 0 1 = 1 := by
  simpa using (rot_scale 0 0).trans (rot_zero 0)

theorem chart_center (s : Model A B) : chartAtModel s 0 = s := by
  have he : planar 0 = 0 := by funext k; fin_cases k <;> rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j k
    change (rot (extendBy 0 0 i) 1 * R s i) j k = _
    rw [extend_zero,no_rotation,Matrix.one_mul]
    rfl
  · funext i
    change T s i + extendBy 0 0 i = _
    rw [extend_zero,add_zero]
    rfl
  · funext i
    change P s i + extendBy (planar 0) 0 i = _
    rw [he,extend_zero,add_zero]
    rfl

theorem chart_gauge {s : Model A B} (hf : fixed s) (hc : calibrated s) (x : Params A B) :
    fixed (chartAtModel s x) ∧ calibrated (chartAtModel s x) ∧
      P (chartAtModel s x) (.inl 0) 2 = P s (.inl 0) 2 := by
  refine ⟨⟨?_,?_⟩,fun i => ?_,?_⟩
  · change rot 0 1 * R s (.inl 0) = 1
    rw [no_rotation,hf.1,Matrix.one_mul]
  · change T s (.inl 0) + 0 = 0
    rw [hf.2,add_zero]
  · exact Pose.product _ _ (rot_proper (extendBy 0 x.1 i) 1) (hc i)
  · change P s (.inl 0) 2 + 0 = _
    rw [add_zero]

variable [Fintype A] [Fintype B]

theorem params_dim : finrank ℝ (Params A B) + 7 =
    6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B) := by
  simp [Params,FreeCamera,FreePoint,Camera,Point,V3,Module.finrank_prod,Module.finrank_pi_fintype]
  ring

theorem chart_smooth (s : Model A B) : ContDiff ℝ 1 (chartAtModel s) := by
  have hw (i : Camera A) : ContDiff ℝ 2 (fun x : Params A B => extendBy 0 x.1 i) := by
    rcases i with i|i
    · cases i using Fin.cases <;> simp [extendBy] <;> fun_prop
    · simp [extendBy]; fun_prop
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
    exact (((Patch.rotation (hw i)).mul (B := fun _ => R s i)
      (fun _ _ => contDiff_const)) j k).of_le (by norm_num)
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    rintro (i|i)
    · cases i using Fin.cases <;> simp [extendBy] <;> fun_prop
    · simp [extendBy]; fun_prop
  · apply contDiff_pi.mpr
    rintro (i|i)
    · cases i using Fin.cases
      · apply contDiff_pi.mpr
        intro k
        fin_cases k <;> simp [extendBy,planar] <;> fun_prop
      · simp [extendBy]; fun_prop
    · simp [extendBy]; fun_prop

end OSG.LocalFamily
