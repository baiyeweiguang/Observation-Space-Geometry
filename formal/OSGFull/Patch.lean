import OSGFull.TrialMap
open Matrix ObsGeom Set Filter
open scoped Topology
noncomputable section
namespace OSG.Patch
variable {T E I : Type} [Fintype T] [Fintype E] [Fintype I]
variable (a : I → T) (p : I → List (E × Bool))
def domain : Set (Param T E) :=
  {x | (∀ j, 0 < r j x) ∧ ∀ i, 0 < walk (a i) (p i) x 2}

theorem opened : IsOpen (domain a p) := by
  unfold domain
  simp only [Set.setOf_and,Set.setOf_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_)
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)
  · unfold r;fun_prop
  · exact continuous_pi_iff.mp (walk_smooth _ _).continuous 2

abbrev Output (I : Type) := EuclideanSpace ℝ (I × Fin 3)
def render (x : Param T E) : Output I :=
  WithLp.toLp 2 fun j => Tracks.camera (x.1 * r (a j.1) x)
    (walk (a j.1) (p j.1) x) j.2

theorem smooth_at {x : Param T E} (hx : x ∈ domain a p) : ContDiffAt ℝ 2 (render a p) x := by
  let f := fun (x : Param T E) (j : I × Fin 3) =>
    Tracks.camera (x.1 * r (a j.1) x) (walk (a j.1) (p j.1) x) j.2
  change ContDiffAt ℝ 2 ((WithLp.toLp 2) ∘ f) x
  apply PiLp.contDiff_toLp.contDiffAt.comp
  apply contDiffAt_pi.mpr
  rintro ⟨i,j⟩
  have h := contDiff_pi.mp (walk_smooth (a i) (p i))
  have hd := (h 2).contDiffAt (x := x)
  have hu := (h (Tracks.pix j)).contDiffAt (x := x)
  have hs : ContDiffAt ℝ 2 (fun z : Param T E => Tracks.shift (z.1 * r (a i) z) j) x := by
    unfold Tracks.shift r
    split <;> fun_prop
  exact (hu.sub hs).div hd (hx.2 i).ne'

def step (v : T → V3) (β α : E → V3) : Param T E :=
  (0,v,fun e => (0,β e,α e))

theorem step_norm (v : T → V3) (β α : E → V3) {ε : ℝ} (h : 0 ≤ ε)
    (hv : ∀ j, ‖v j‖ ≤ ε) (hb : ∀ e, ‖β e‖ ≤ ε) (ha : ∀ e, ‖α e‖ ≤ ε) :
    ‖step v β α‖ ≤ ε := by
  simp only [step,Prod.norm_def,max_le_iff,norm_zero,pi_norm_le_iff_of_nonneg h]
  exact ⟨h,fun j l => (norm_le_pi_norm _ l).trans (hv j),fun e => ⟨h,fun l => 
    (norm_le_pi_norm _ l).trans (hb e),fun l => (norm_le_pi_norm _ l).trans (ha e)⟩⟩

theorem finite_patch (K : Set (Param T E)) (hc : IsCompact K) (hu : K ⊆ domain a p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ v : T → V3, ∀ β α : E → V3,
     ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → (∀ j, ‖v j‖ ≤ ε) → (∀ e, ‖β e‖ ≤ ε) → (∀ e, ‖α e‖ ≤ ε) →
      ∀ t ∈ Icc (0:ℝ) 1, x+t • step v β α ∈ domain a p ∧
        ‖Uniform.defect (render a p) x (step v β α) t‖ ≤ C*ε^2*t^2 := by
  obtain ⟨δ,C,hd,hc',hs⟩ := Uniform.compact_trial K _ (render a p) hc (opened a p) hu
    (fun _ => smooth_at a p)
  exact ⟨δ,C,hd,hc',fun x hx v β α ε h he hv hb ha =>
    hs x hx _ ε (step_norm v β α h hv hb ha) he⟩

theorem strict {ι : Type} {l : Filter ι} (K : Set (Param T E)) (hc : IsCompact K)
    (hu : K ⊆ domain a p) (x : ι → Param T E) (v : ι → T → V3) (β α : ι → E → V3)
    (ε : ι → ℝ) (he : Tendsto ε l (𝓝 0)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : ∀ᶠ j in l, x j ∈ K ∧ 0 ≤ ε j ∧ (∀ k, ‖v j k‖ ≤ ε j) ∧
      (∀ e, ‖β j e‖ ≤ ε j) ∧ (∀ e, ‖α j e‖ ≤ ε j))
    (W : ι → Output I) (c : I × Fin 3) (z : ℝ) (hz : z ≠ 0)
    (hW : Tendsto (fun j => W j c) l (𝓝 z)) :
    ∀ᶠ j in l, ‖Uniform.defect (render a p) (x j) (step (v j) (β j) (α j)) t‖ < ‖W j‖ := by
  obtain ⟨δ,C,hd,_,hs⟩ := finite_patch a p K hc hu
  refine Uniform.compare _ W (fun u => u c)
    (fun u => by simpa using PiLp.norm_apply_le u c) z hz ε he C t ?_ hW
  filter_upwards [hw,he.eventually (gt_mem_nhds hd)] with j hj ht'
  obtain ⟨hk,hn,hv,hb,ha⟩ := hj
  exact (hs (x j) hk _ _ _ _ hn ht'.le hv hb ha t ht).2
end OSG.Patch
