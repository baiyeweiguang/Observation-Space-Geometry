import OSGFull.ProbeTriangulation
import OSGFull.ProbeSmooth
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Output := (Fin 3 → V3) × V3 × Depths × Depths
def result (V : M3) (t : V3) (u v : Depths) : Output :=
  (fun i j => V i j,dir t,fun j => u j / len t,fun j => v j / len t)

def decode (p : Slot) (i j : Fin 8) (d : Rays) : Output :=
  let V := orient d p i j
  (fun k l => V k l,dir (delta d p V i),
    fun k => len (rightRay d p k) / len (delta d p V k),
    fun k => len (leftRay d p k) / len (delta d p V k))

structure Regular (d : Rays) (p : Slot) (i j : Fin 8) : Prop where
  det : Full (system d p)
  left : ∀ k, leftRay d p k ≠ 0
  frame : (source d p i j).det ≠ 0

variable {d : Rays} {p : Slot} {V : M3} {t : V3} {u v : Depths} {i j : Fin 8}

theorem decode_eq (hf : Fit d V t u v) (hr : Regular d p i j) :
    decode p i j d = result V t u v := by
  simp only [decode,orient_eq hf hr.det hr.frame]
  exact Prod.ext rfl (Prod.ext (direction_eq hf hr.det i (hr.left i))
    (Prod.ext (funext fun k => (depths_eq hf hr.det k (hr.left k)).1)
      (funext fun k => (depths_eq hf hr.det k (hr.left k)).2)))

def MatSmooth (M : Rays → M3) (d : Rays) :=
  ∀ a b, ContDiffAt ℝ 1 (fun q => M q a b) d

theorem MatSmooth.tr {M : Rays → M3} (h : MatSmooth M d) :
    MatSmooth (fun q => (M q)ᵀ) d := fun a b => h b a

theorem MatSmooth.mul {M N : Rays → M3} (hm : MatSmooth M d) (hn : MatSmooth N d) :
    MatSmooth (fun q => M q * N q) d := by
  intro a b
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((hm a 0).mul (hn 0 b)).add ((hm a 1).mul (hn 1 b))).add ((hm a 2).mul (hn 2 b))

theorem MatSmooth.mv {M : Rays → M3} {x : Rays → V3}
    (hm : MatSmooth M d) (hx : ContDiffAt ℝ 1 x d) :
    ContDiffAt ℝ 1 (fun q => M q *ᵥ x q) d := by
  refine contDiffAt_pi.mpr fun a => ?_
  have h := contDiffAt_pi.mp hx
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  exact (((hm a 0).mul (h 0)).add ((hm a 1).mul (h 1))).add ((hm a 2).mul (h 2))

theorem MatSmooth.det {M : Rays → M3} (h : MatSmooth M d) :
    ContDiffAt ℝ 1 (fun q => (M q).det) d := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.mul

theorem MatSmooth.inv {M : Rays → M3} (h : MatSmooth M d) (hn : (M d).det ≠ 0) :
    MatSmooth (fun q => (M q)⁻¹) d := by
  intro a b
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply (h.det.inv hn).mul
  fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three] <;>
    repeat' first | exact h _ _ | apply ContDiffAt.sub | apply ContDiffAt.add |
      apply ContDiffAt.mul | apply ContDiffAt.neg

theorem mat_frame {a b : Rays → V3} (ha : ContDiffAt ℝ 1 a d) (hb : ContDiffAt ℝ 1 b d) :
    MatSmooth (fun q => frame (a q) (b q)) d := by
  have h := contDiffAt_pi.mp ha
  have g := contDiffAt_pi.mp hb
  intro r c
  fin_cases r <;> fin_cases c <;> simp [frame,cross_apply] <;>
    repeat' first | exact h _ | exact g _ | apply ContDiffAt.sub | apply ContDiffAt.mul

theorem smooth_len {x : Rays → V3} (hx : ContDiffAt ℝ 1 x d) (hn : x d ≠ 0) :
    ContDiffAt ℝ 1 (fun q => len (x q)) d := by
  have h := contDiffAt_pi.mp hx
  have hh : ContDiffAt ℝ 1 (fun q => x q ⬝ᵥ x q) d := by
    simp only [dotProduct,Fin.sum_univ_three]
    exact (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  exact hh.sqrt (dot_nonzero3 _ hn).ne'

theorem smooth_dir {x : Rays → V3} (hx : ContDiffAt ℝ 1 x d) (hn : x d ≠ 0) :
    ContDiffAt ℝ 1 (fun q => dir (x q)) d :=
  ((smooth_len hx hn).inv (len_pos hn).ne').smul hx

theorem smooth_epi (d : Rays) (p : Slot) : MatSmooth (fun q => epi q p) d :=
  fun a b => (epi_analytic p d a b).of_le (by simp)

theorem smooth_left (d : Rays) (p : Slot) (k : Fin 8) :
    ContDiffAt ℝ 1 (fun q => leftRay q p k) d :=
  ((smooth_epi d p).tr.mul (smooth_epi d p)).mv (x := fun q => (q k).1) (by fun_prop)

theorem smooth_right (d : Rays) (p : Slot) (k : Fin 8) :
    ContDiffAt ℝ 1 (fun q => rightRay q p k) d :=
  ((smooth_epi d p).mul (smooth_epi d p).tr).mv (x := fun q => (q k).2) (by fun_prop)

theorem smooth_source (hr : Regular d p i j) : MatSmooth (fun q => source q p i j) d :=
  mat_frame (smooth_dir (smooth_left d p i) (hr.left i))
    (smooth_dir (smooth_left d p j) (hr.left j))

theorem regular_open (hr : Regular d p i j) : ∀ᶠ q in 𝓝 d, Regular q p i j := by
  have hl : ∀ᶠ q in 𝓝 d, ∀ k, leftRay q p k ≠ 0 :=
    eventually_all.mpr fun k => (smooth_left d p k).continuousAt.eventually_ne (hr.left k)
  filter_upwards [hl,system_near p d hr.det,
    (smooth_source hr).det.continuousAt.eventually_ne hr.frame] with q h1 h2 h3
  exact ⟨h2,h1,h3⟩

theorem smooth_decode (hf : Fit d V t u v) (hr : Regular d p i j) :
    ContDiffAt ℝ 1 (decode p i j) d := by
  have h (k) := transverse_right hf hr.det k (hr.left k)
  have ht : MatSmooth (fun q => target q p i j) d :=
    mat_frame (smooth_dir (smooth_right d p i) (h i)) (smooth_dir (smooth_right d p j) (h j))
  have ho : MatSmooth (fun q => orient q p i j) d :=
    (((smooth_source hr).inv hr.frame).mul ht).tr
  let z (k : Fin 8) (q : Rays) := delta q p (orient q p i j) k
  have hz (k) : ContDiffAt ℝ 1 (z k) d :=
    ((smooth_len (smooth_right d p k) (h k)).smul
      (show ContDiffAt ℝ 1 (fun q : Rays => (q k).1) d by fun_prop)).sub
      ((smooth_len (smooth_left d p k) (hr.left k)).smul
        (ho.tr.mv (x := fun q => (q k).2) (by fun_prop)))
  have hn (k) : z k d ≠ 0 := by
    rw [show z k d = delta d p V k by unfold z; rw [orient_eq hf hr.det hr.frame]]
    exact delta_ne hf hr.det k (hr.left k)
  exact ContDiffAt.prodMk (contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ho a b)
    ((smooth_dir (hz i) (hn i)).prodMk (ContDiffAt.prodMk
      (contDiffAt_pi.mpr fun k => (smooth_len (smooth_right d p k) (h k)).div
        (smooth_len (hz k) (hn k)) (len_pos (hn k)).ne')
      (contDiffAt_pi.mpr fun k => (smooth_len (smooth_left d p k) (hr.left k)).div
        (smooth_len (hz k) (hn k)) (len_pos (hn k)).ne')))

end OSG.Probe
