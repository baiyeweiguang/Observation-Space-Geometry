import OSGFull.ProbeSelect
open Matrix Module ObsGeom OSG.Pose Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def faces (V : M3) (t : V3) := {x : V3 | 0 < x 2 ∧ 0 < (V *ᵥ (x-t)) 2}

theorem off_in_open {t : V3} (ht : t ≠ 0) {U : Set V3} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, t ⨯₃ x ≠ 0 := by
  by_contra! hz
  have hc : ContDiff ℝ ω (fun x => t ⨯₃ x) := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;> simp [cross_apply] <;> fun_prop
  have ha : AnalyticOnNhd ℝ (fun x => t ⨯₃ x) Set.univ :=
    fun _ _ => hc.contDiffAt.analyticAt
  obtain ⟨a,hu⟩ := hu
  have he : (fun x => t ⨯₃ x) =ᶠ[𝓝 a] 0 := by
    filter_upwards [ho.mem_nhds hu] with x hx
    exact hz x hx
  apply line_ne (V := 1) (by simp [Proper]) ht
  rw [Matrix.one_mul]
  apply Matrix.mulVec_injective
  funext x
  rw [spin,zero_mulVec]
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ a) he (Set.mem_univ x)

theorem patch_nonempty {V : M3} {t : V3} (ht : t ≠ 0)
    (h : (faces V t).Nonempty) : (patch V t).Nonempty := by
  have hc : Continuous (fun x : V3 => (V *ᵥ (x-t)) 2) := by
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    fun_prop
  have ho : IsOpen (faces V t) :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt continuous_const hc)
  obtain ⟨x,hx,he⟩ := off_in_open ht ho h
  exact ⟨x,hx.1,hx.2,he⟩

def axis (a : Camera) : V3 := a.1 2

theorem axis_one {a : Camera} (ha : Proper a.1) : axis a ⬝ᵥ axis a = 1 :=
  (congrArg (fun M : M3 => M 2 2) (Matrix.mul_eq_one_comm.mp ha.1)).trans
    (Matrix.one_apply_eq 2)

theorem common_positive {a b : Camera} (ha : Proper a.1) (hb : Proper b.1)
    (hne : axis a ≠ -axis b) (hc : 0 ≤ view a b.2 2) :
    ∃ x, 0 < view a x 2 ∧ 0 < view b x 2 := by
  let d := axis a + axis b
  have hd : d ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have hp := dot_nonzero3 _ hd
  have he : axis a ⬝ᵥ d = axis b ⬝ᵥ d := by
    unfold d
    rw [dotProduct_add,dotProduct_add,axis_one ha,axis_one hb,dotProduct_comm (axis a),add_comm]
  have h : 0 < axis b ⬝ᵥ d := by
    change 0 < (axis a + axis b) ⬝ᵥ d at hp
    rw [add_dotProduct,he] at hp
    linarith
  refine ⟨b.2+d,?_,?_⟩
  · change 0 < axis a ⬝ᵥ (b.2+d-a.2)
    rw [add_sub_right_comm,dotProduct_add,he]
    exact add_pos_of_nonneg_of_pos hc h
  · change 0 < axis b ⬝ᵥ (b.2+d-b.2)
    rwa [add_sub_cancel_left]

theorem private_tracks {a b : Camera} (ha : Proper a.1) (hb : Proper b.1)
    (hne : axis a ≠ -axis b) (hc : 0 ≤ view a b.2 2) (ht : b.2 ≠ a.2) :
    ∃ X : Tracks, Seen a b X ∧ Eight (pairScene a b X) := by
  let V := b.1 * a.1ᵀ
  let t := view a b.2
  have hv : Proper V := Pose.product _ _ hb (proper_transpose ha)
  have htn : t ≠ 0 := by
    intro h
    apply ht
    have he := congrArg a.1ᵀ.mulVec h
    unfold t view at he
    rw [mulVec_mulVec,ha.1,one_mulVec,mulVec_zero] at he
    exact sub_eq_zero.mp he
  obtain ⟨x,hx,hx'⟩ := common_positive ha hb hne hc
  have hu : (faces V t).Nonempty :=
    ⟨view a x,hx,by change 0 < ((b.1 * a.1ᵀ) *ᵥ (view a x - view a b.2)) 2
                    rw [two_frames ha]; exact hx'⟩
  obtain ⟨Y,hY,he⟩ := points_in_open hv htn (patch_open V t) (patch_nonempty htn hu)
    (Subset.refl _)
  let X : Tracks := fun k => a.1ᵀ *ᵥ Y k + a.2
  have hx1 (k) : view a (X k) = Y k := by
    rw [view,show X k = _ from rfl,add_sub_cancel_right,mulVec_mulVec,
      Matrix.mul_eq_one_comm.mp ha.1,one_mulVec]
  have hx2 (k) : view b (X k) = V *ᵥ (Y k-t) := by
    rw [← two_frames ha,hx1]
  refine ⟨X,⟨ha,hb,fun k => ?_,fun k => ?_⟩,?_⟩
  · rw [hx1]; exact (hY k).1
  · rw [hx2]; exact (hY k).2.1
  · have hm : pairScene a b X = placement V t Y :=
      Prod.ext rfl (Prod.ext rfl (funext hx1))
    rwa [hm]

end OSG.Probe
