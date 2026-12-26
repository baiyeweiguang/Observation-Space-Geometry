import OSGFull.ProbeOrtho
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

theorem secondRow_analytic (U : Fin 3 → V3) : ContDiffAt ℝ ω secondRow U :=
  analytic_cross (analytic_cross (u := fun V => V 0) (v := fun V => V 1)
    (x := U) (by fun_prop) (by fun_prop)) (v := fun V => V 0) (by fun_prop)

theorem rowChart_open {U : Fin 3 → V3} (h : rowChart U) : ∀ᶠ V in 𝓝 U, rowChart V := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne h.1,
    (secondRow_analytic U).continuousAt.eventually_ne h.2] with V hV hW
  exact ⟨hV,hW⟩

theorem dir_analytic {x : V3} (hx : x ≠ 0) : ContDiffAt ℝ ω dir x := by
  have h : ContDiffAt ℝ ω (fun y : V3 => y) x := contDiffAt_id
  have he : ContDiffAt ℝ ω len x := (analytic_dot h h).sqrt (dot_nonzero3 _ hx).ne'
  exact (he.inv (len_pos hx).ne').smul h

theorem ortho_analytic {U : Fin 3 → V3} (h : rowChart U) : ContDiffAt ℝ ω ortho U := by
  have hm := (dir_analytic h.1).comp (f := fun V : Fin 3 → V3 => V 0) U (by fun_prop)
  have hn := (dir_analytic h.2).comp U (secondRow_analytic U)
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hm
  · exact hn
  · exact analytic_cross hm hn

variable {C P : Type}
def Calibrated (u : Boundary C P) := ∀ i, Proper (Matrix.of (u.1 i).1)
def Chart (u : Boundary C P) := ∀ i, rowChart (u.1 i).1
def rectify (u : Boundary C P) : Boundary C P :=
  (fun i => (ortho (u.1 i).1,(u.1 i).2),u.2)

variable {u : Boundary C P}

theorem Calibrated.chart (h : Calibrated u) : Chart u :=
  fun i => rowChart_of_proper (h i)

theorem Chart.calibrated (h : Chart u) : Calibrated (rectify u) :=
  fun i => ortho_proper (h i)

theorem Calibrated.rectify_eq (h : Calibrated u) : rectify u = u :=
  Prod.ext (funext fun i => Prod.ext (ortho_eq (h i)) rfl) rfl

theorem Chart.eventually [Finite C] (h : Chart u) : ∀ᶠ v in 𝓝 u, Chart v := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun v : Boundary C P => (v.1 i).1) := by fun_prop
  exact (hc.continuousAt (x := u)).tendsto.eventually (rowChart_open (h i))

theorem Chart.analytic [Fintype C] [Fintype P] (h : Chart u) : ContDiffAt ℝ ω rectify u := by
  unfold rectify
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ContDiffAt.prodMk ?_ ?_) ?_
  · exact (ortho_analytic (h i)).comp (f := fun v : Boundary C P => (v.1 i).1) u (by fun_prop)
  · fun_prop
  · fun_prop

end OSG.Probe
