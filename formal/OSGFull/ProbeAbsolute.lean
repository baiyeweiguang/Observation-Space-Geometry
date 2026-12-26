import OSGFull.ProbeFrame
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def reversed (a : Camera) : Camera := (a.1ᵀ,-(a.1 *ᵥ a.2))

theorem reverse_view {a : Camera} (ha : Proper a.1) (x : V3) :
    view (reversed a) (view a x) = x := by
  change a.1ᵀ *ᵥ (a.1 *ᵥ (x-a.2) - -(a.1 *ᵥ a.2)) = x
  rw [sub_neg_eq_add,← mulVec_add,sub_add_cancel,mulVec_mulVec,ha.1,one_mulVec]

theorem reverse_scene {a : Camera} (ha : Proper a.1) (s : Scene) :
    let t := pairScene a (camera s) s.2.2
    pairScene (reversed a) (camera t) t.2.2 = s := by
  refine Prod.ext ?_ (Prod.ext (reverse_view ha s.2.1) (funext fun k => reverse_view ha (s.2.2 k)))
  funext j k
  change ((rotation s * a.1ᵀ) * (a.1ᵀ)ᵀ) j k = _
  rw [transpose_transpose,Matrix.mul_assoc,ha.1,Matrix.mul_one]
  rfl

variable {C P : Type}

theorem reverse_frame {a : Camera} (ha : Proper a.1) (s : World C P) :
    inFrame (reversed a) (inFrame a s) = s :=
  Prod.ext (reverse_scene ha s.1) (Prod.ext
    (funext fun i => Prod.ext (reverse_scene ha (s.2.1 i).1)
      (funext fun k => reverse_view ha ((s.2.1 i).2 k)))
    (funext fun j => reverse_view ha (s.2.2 j)))

theorem change_continuous (a : Camera) :
    Continuous (fun s : Scene => pairScene a (camera s) s.2.2) := by
  unfold pairScene
  apply Continuous.prodMk
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    simp [camera,rotation,Matrix.mul_apply,Fin.sum_univ_three]
    fun_prop
  · apply Continuous.prodMk
    · simp only [camera,view]
      fun_prop
    · refine continuous_pi fun i => ?_
      simp only [view]
      fun_prop

theorem frame_continuous (a : Camera) :
    Continuous (inFrame (C := C) (P := P) a) := by
  apply Continuous.prodMk
  · exact (change_continuous a).comp continuous_fst
  apply Continuous.prodMk
  · refine continuous_pi fun i => Continuous.prodMk ?_ ?_
    · exact (change_continuous a).comp (f := fun s : World C P => (s.2.1 i).1) (by fun_prop)
    · refine continuous_pi fun k => ?_
      change Continuous (fun s : World C P => view a ((s.2.1 i).2 k))
      unfold view
      fun_prop
  · refine continuous_pi fun j => ?_
    change Continuous (fun s : World C P => view a (s.2.2 j))
    unfold view
    fun_prop

/-- Similarity normalization fixes the first reference pose and the distance
    between references to the target values. -/
def matchTarget (a : Camera) (s : World C P) (b : Camera) (t : World C P) :=
  inFrame (reversed a) (fixGauge (inFrame a s) (inFrame b t))

variable [Fintype C] [Fintype P]

theorem physical_convergence {a : Camera} {s : World C P} (ha : Admissible a s)
    (hs : Test (inFrame a s)) (b : ℕ → Camera) (t : ℕ → World C P)
    (ht : ∀ n, Admissible (b n) (t n))
    (hc : Tendsto (fun n => total (direct (b n) (t n)) (direct a s)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (t n).1.2.1 ≠ (b n).2) ∧
      Tendsto (fun n => matchTarget a s (b n) (t n)) atTop (𝓝 s) := by
  have he : Tendsto (fun n => total (observe (inFrame (b n) (t n))) (observe (inFrame a s)))
      atTop (𝓝 0) := by
    simpa only [observe_frame ha,observe_frame (ht _)] using hc
  obtain ⟨hn,hl⟩ := convergence hs _ (fun n => physical_frame (ht n)) he
  have hv := ((frame_continuous (reversed a)).continuousAt
    (x := inFrame a s)).tendsto.comp hl
  rw [reverse_frame ha.reference.firstRot] at hv
  refine ⟨?_,hv⟩
  filter_upwards [hn] with n h hz
  apply h
  change (b n).1 *ᵥ ((t n).1.2.1 - (b n).2) = 0
  rw [hz,sub_self,mulVec_zero]

end OSG.Probe
