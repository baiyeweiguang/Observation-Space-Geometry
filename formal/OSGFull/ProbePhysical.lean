import OSGFull.ProbeDecode
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Scene := (Fin 3 → V3) × V3 × (Fin 8 → V3)
abbrev Image := Fin 8 → Bool → Fin 2 → ℝ

def rotation (s : Scene) := Matrix.of s.1
def ray (p : Fin 2 → ℝ) : V3 := ![p 0,p 1,1]
def pixel (x : V3) (i : Fin 2) := x i.castSucc / x 2
def rays (y : Image) : Rays := fun j => (ray (y j false),ray (y j true))
def first (s : Scene) (j : Fin 8) := s.2.2 j
def second (s : Scene) (j : Fin 8) := rotation s *ᵥ (s.2.2 j - s.2.1)
def image (s : Scene) : Image := fun j b => pixel (if b then second s j else first s j)

def legal (s : Scene) :=
  Proper (rotation s) ∧ (∀ j, 0 < first s j 2) ∧ (∀ j, 0 < second s j 2)
def normalized (s : Scene) : Scene :=
  (s.1,dir s.2.1,(len s.2.1)⁻¹ • s.2.2)
def reconstruct (p : Slot) (i j : Fin 8) (y : Image) : Scene :=
  let w := decode p i j (rays y)
  (w.1,w.2.1,fun k => w.2.2.1 k • ray (y k false))

theorem ray_pixel (x : V3) (hx : 0 < x 2) : x 2 • ray (pixel x) = x := by
  funext i
  fin_cases i <;> simp [ray,pixel] <;> field_simp

theorem scene_fit {s : Scene} (hs : legal s) :
    Fit (rays (image s)) (rotation s) s.2.1 (fun k => first s k 2) (fun k => second s k 2) := by
  refine ⟨hs.1,hs.2.1,hs.2.2,fun k => ?_⟩
  change rotation s *ᵥ (first s k 2 • ray (pixel (first s k)) - s.2.1) =
    second s k 2 • ray (pixel (second s k))
  rw [ray_pixel _ (hs.2.1 k),ray_pixel _ (hs.2.2 k)]
  rfl

variable {s : Scene} {p : Slot} {i j : Fin 8}

theorem reconstruct_eq (hs : legal s) (hr : Regular (rays (image s)) p i j) :
    reconstruct p i j (image s) = normalized s := by
  simp only [reconstruct,decode_eq (scene_fit hs) hr,result]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  change (first s k 2 / len s.2.1) • ray (pixel (first s k)) =
    (len s.2.1)⁻¹ • first s k
  rw [div_eq_mul_inv,mul_comm,← smul_smul,ray_pixel _ (hs.2.1 k)]

theorem ray_smooth : ContDiff ℝ 1 ray := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k <;> simp [ray] <;> fun_prop

theorem rays_smooth : ContDiff ℝ 1 rays := by
  refine contDiff_pi.mpr fun k => ContDiff.prodMk ?_ ?_
  · exact ray_smooth.comp (f := fun y : Image => y k false) (by fun_prop)
  · exact ray_smooth.comp (f := fun y : Image => y k true) (by fun_prop)

theorem image_smooth (hs : legal s) : ContDiffAt ℝ 1 image s := by
  have h (k : Fin 8) (c : Fin 3) :
      ContDiffAt ℝ 1 (fun a => second a k c) s := by
    simp [second,rotation,mulVec,dotProduct,Fin.sum_univ_three]
    fun_prop
  refine contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun l => ?_
  cases b
  · exact ContDiffAt.div (f := fun a : Scene => a.2.2 k l.castSucc)
      (g := fun a => a.2.2 k 2) (by fun_prop) (by fun_prop) (hs.2.1 k).ne'
  · exact (h k l.castSucc).div (h k 2) (hs.2.2 k).ne'

theorem reconstruct_smooth (hs : legal s) (hr : Regular (rays (image s)) p i j) :
    ContDiffAt ℝ 1 (reconstruct p i j) (image s) := by
  let f (q : Image × Output) : Scene :=
    (q.2.1,q.2.2.1,fun k => q.2.2.2.1 k • ray (q.1 k false))
  have hf : ContDiff ℝ 1 f := by
    apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun q : Image × Output => q.2.1)
      fun_prop
    apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun q : Image × Output => q.2.2.1)
      fun_prop
    refine contDiff_pi.mpr fun k => ContDiff.smul ?_ ?_
    · fun_prop
    exact ray_smooth.comp (f := fun q : Image × Output => q.1 k false) (by fun_prop)
  have hw := (smooth_decode (scene_fit hs) hr).comp (image s) rays_smooth.contDiffAt
  exact hf.contDiffAt.comp (f := fun y => (y,decode p i j (rays y))) (image s)
    (contDiffAt_id.prodMk hw)

end OSG.Probe
