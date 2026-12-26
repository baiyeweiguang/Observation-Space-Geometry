import OSGFull.ProbePair
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

theorem matrix_cramer_analytic {I : Type} [Fintype I] [DecidableEq I]
    (M : Rays → Matrix I I ℝ) (d : Rays)
    (h : ∀ i j, ContDiffAt ℝ ω (fun q => M q i j) d)
    (b : I → ℝ) (k : I) : ContDiffAt ℝ ω (fun q => (M q).cramer b k) d := by
  have he (q : Rays) : (M q).cramer b k = ((M q).updateCol k b).det :=
    Matrix.cramer_apply _ _ _
  simp only [he]
  refine (LocalFamily.analytic_det (fun q => (M q).updateCol k b) d ?_).contDiffAt
  intro i j
  by_cases hj : j = k
  · subst j
    simp
    exact contDiffAt_const
  · simp only [Matrix.updateCol_ne hj]
    exact h i j

theorem row_analytic (p : Slot) (d : Rays) (x : Option (Fin 8)) (y : Slot) :
    ContDiffAt ℝ ω (fun q : Rays => match x with
      | none => if y = p then (1:ℝ) else 0
      | some j => (q j).2 y.1 * (q j).1 y.2) d := by
  cases x <;> simp <;> fun_prop

theorem entry_analytic (p : Slot) (d : Rays) (i j : Slot) :
    ContDiffAt ℝ ω (fun q : Rays => system q p i j) d :=
  row_analytic p d (row i) j

theorem epi_analytic (p : Slot) (d : Rays) (i j : Fin 3) :
    ContDiffAt ℝ ω (fun q : Rays => epi q p i j) d :=
  matrix_cramer_analytic (fun q => system q p) d (entry_analytic p d) substRow (i,j)

def Full {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) := M.det ≠ 0

theorem full_near {I : Type} [Fintype I] [DecidableEq I]
    (M : Rays → Matrix I I ℝ) (d : Rays)
    (h : ∀ i j, ContDiffAt ℝ ω (fun q => M q i j) d)
    (hd : Full (M d)) : ∀ᶠ q in 𝓝 d, Full (M q) :=
  (LocalFamily.analytic_det M d h).continuousAt.eventually_ne hd

theorem system_near (p : Slot) (d : Rays) (hd : Full (system d p)) :
    ∀ᶠ q in 𝓝 d, Full (system q p) :=
  full_near (fun q => system q p) d (entry_analytic p d) hd

end OSG.Probe
