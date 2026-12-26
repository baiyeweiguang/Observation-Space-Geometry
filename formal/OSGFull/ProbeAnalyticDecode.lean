import OSGFull.ProbeEight
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

/-- The pair decoder extends analytically in all eight pixel pairs, even
    where nearby measurements may have no physical realization. -/
def MatAnalytic (M : Rays → M3) (d : Rays) :=
  ∀ a b, ContDiffAt ℝ ω (fun q => M q a b) d

variable {d : Rays} {p : Slot} {V : M3} {t : V3} {u v : Depths} {i j : Fin 8}

theorem MatAnalytic.tr {M : Rays → M3} (h : MatAnalytic M d) :
    MatAnalytic (fun q => (M q)ᵀ) d := fun a b => h b a

theorem MatAnalytic.mul {M N : Rays → M3} (hm : MatAnalytic M d) (hn : MatAnalytic N d) :
    MatAnalytic (fun q => M q * N q) d := by
  intro a b
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((hm a 0).mul (hn 0 b)).add ((hm a 1).mul (hn 1 b))).add ((hm a 2).mul (hn 2 b))

theorem MatAnalytic.mv {M : Rays → M3} {x : Rays → V3}
    (hm : MatAnalytic M d) (hx : ContDiffAt ℝ ω x d) :
    ContDiffAt ℝ ω (fun q => M q *ᵥ x q) d := by
  refine contDiffAt_pi.mpr fun a => ?_
  have h := contDiffAt_pi.mp hx
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  exact (((hm a 0).mul (h 0)).add ((hm a 1).mul (h 1))).add ((hm a 2).mul (h 2))

theorem MatAnalytic.det {M : Rays → M3} (h : MatAnalytic M d) :
    ContDiffAt ℝ ω (fun q => (M q).det) d := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.mul

theorem MatAnalytic.inv {M : Rays → M3} (h : MatAnalytic M d) (hn : (M d).det ≠ 0) :
    MatAnalytic (fun q => (M q)⁻¹) d := by
  intro a b
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply (h.det.inv hn).mul
  fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three] <;>
    repeat' first | exact h _ _ | apply ContDiffAt.sub | apply ContDiffAt.add |
      apply ContDiffAt.mul | apply ContDiffAt.neg

theorem analytic_frame {a b : Rays → V3} (ha : ContDiffAt ℝ ω a d) (hb : ContDiffAt ℝ ω b d) :
    MatAnalytic (fun q => frame (a q) (b q)) d := by
  have h := contDiffAt_pi.mp ha
  have g := contDiffAt_pi.mp hb
  intro r c
  fin_cases r <;> fin_cases c <;> simp [frame,cross_apply] <;>
    repeat' first | exact h _ | exact g _ | apply ContDiffAt.sub | apply ContDiffAt.mul

theorem analytic_len {x : Rays → V3} (hx : ContDiffAt ℝ ω x d) (hn : x d ≠ 0) :
    ContDiffAt ℝ ω (fun q => len (x q)) d := by
  have h := contDiffAt_pi.mp hx
  have hh : ContDiffAt ℝ ω (fun q => x q ⬝ᵥ x q) d := by
    simp only [dotProduct,Fin.sum_univ_three]
    exact (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  exact hh.sqrt (dot_nonzero3 _ hn).ne'

theorem analytic_dir {x : Rays → V3} (hx : ContDiffAt ℝ ω x d) (hn : x d ≠ 0) :
    ContDiffAt ℝ ω (fun q => dir (x q)) d :=
  ((analytic_len hx hn).inv (len_pos hn).ne').smul hx

theorem analytic_epi (d : Rays) (p : Slot) : MatAnalytic (fun q => epi q p) d :=
  fun a b => epi_analytic p d a b

theorem analytic_left (d : Rays) (p : Slot) (k : Fin 8) :
    ContDiffAt ℝ ω (fun q => leftRay q p k) d :=
  ((analytic_epi d p).tr.mul (analytic_epi d p)).mv (x := fun q => (q k).1) (by fun_prop)

theorem analytic_right (d : Rays) (p : Slot) (k : Fin 8) :
    ContDiffAt ℝ ω (fun q => rightRay q p k) d :=
  ((analytic_epi d p).mul (analytic_epi d p).tr).mv (x := fun q => (q k).2) (by fun_prop)

theorem analytic_source (hr : Regular d p i j) : MatAnalytic (fun q => source q p i j) d :=
  analytic_frame (analytic_dir (analytic_left d p i) (hr.left i))
    (analytic_dir (analytic_left d p j) (hr.left j))

theorem analytic_decode (hf : Fit d V t u v) (hr : Regular d p i j) :
    ContDiffAt ℝ ω (decode p i j) d := by
  have h (k) := transverse_right hf hr.det k (hr.left k)
  have ht : MatAnalytic (fun q => target q p i j) d :=
    analytic_frame (analytic_dir (analytic_right d p i) (h i)) (analytic_dir (analytic_right d p j) (h j))
  have ho : MatAnalytic (fun q => orient q p i j) d :=
    (((analytic_source hr).inv hr.frame).mul ht).tr
  let z (k : Fin 8) (q : Rays) := delta q p (orient q p i j) k
  have hz (k) : ContDiffAt ℝ ω (z k) d :=
    ((analytic_len (analytic_right d p k) (h k)).smul
      (show ContDiffAt ℝ ω (fun q : Rays => (q k).1) d by fun_prop)).sub
      ((analytic_len (analytic_left d p k) (hr.left k)).smul
        (ho.tr.mv (x := fun q => (q k).2) (by fun_prop)))
  have hn (k) : z k d ≠ 0 := by
    rw [show z k d = delta d p V k by unfold z; rw [orient_eq hf hr.det hr.frame]]
    exact delta_ne hf hr.det k (hr.left k)
  exact ContDiffAt.prodMk (contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ho a b)
    ((analytic_dir (hz i) (hn i)).prodMk (ContDiffAt.prodMk
      (contDiffAt_pi.mpr fun k => (analytic_len (analytic_right d p k) (h k)).div
        (analytic_len (hz k) (hn k)) (len_pos (hn k)).ne')
      (contDiffAt_pi.mpr fun k => (analytic_len (analytic_left d p k) (hr.left k)).div
        (analytic_len (hz k) (hn k)) (len_pos (hn k)).ne')))

theorem ray_analytic : ContDiff ℝ ω ray := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k <;> simp [ray] <;> fun_prop

theorem rays_analytic : ContDiff ℝ ω rays := by
  refine contDiff_pi.mpr fun k => ContDiff.prodMk ?_ ?_
  · exact ray_analytic.comp (f := fun y : Image => y k false) (by fun_prop)
  · exact ray_analytic.comp (f := fun y : Image => y k true) (by fun_prop)


variable {s : Scene}

theorem reconstruct_analytic (hs : legal s) (hr : Regular (rays (image s)) p i j) :
    ContDiffAt ℝ ω (reconstruct p i j) (image s) := by
  let f (q : Image × Output) : Scene :=
    (q.2.1,q.2.2.1,fun k => q.2.2.2.1 k • ray (q.1 k false))
  have hf : ContDiff ℝ ω f := by
    apply ContDiff.prodMk
    · change ContDiff ℝ ω (fun q : Image × Output => q.2.1)
      fun_prop
    apply ContDiff.prodMk
    · change ContDiff ℝ ω (fun q : Image × Output => q.2.2.1)
      fun_prop
    refine contDiff_pi.mpr fun k => ContDiff.smul ?_ ?_
    · fun_prop
    exact ray_analytic.comp (f := fun q : Image × Output => q.1 k false) (by fun_prop)
  have hw := (analytic_decode (scene_fit hs) hr).comp (image s) rays_analytic.contDiffAt
  exact hf.contDiffAt.comp (f := fun y => (y,decode p i j (rays y))) (image s)
    (contDiffAt_id.prodMk hw)

theorem stretch_analytic (c : ℝ) : ContDiff ℝ ω (stretch c) := by
  unfold stretch
  fun_prop

theorem calibrated_analytic_inverse (h : Eight s) :
    ∃ f : Image → Scene, ContDiffAt ℝ ω f (image s) ∧
      ∀ᶠ y in 𝓝 (image s), ∀ a, legal a → image a = y →
        a.2.1 ≠ 0 ∧ f y = gauge s a := by
  obtain ⟨p,j,hr⟩ := chart_of_eight h
  refine ⟨stretch (len s.2.1) ∘ reconstruct p 0 j,
    (stretch_analytic _).contDiffAt.comp _ (reconstruct_analytic h.physical hr),?_⟩
  filter_upwards [nearby_rays hr] with y hy a ha he
  subst y
  exact ⟨baseline_ne (scene_fit ha) hy.det,congrArg (stretch _) (reconstruct_eq ha hy)⟩

end OSG.Probe
