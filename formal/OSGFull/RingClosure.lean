import OSGFull.RingData
open Matrix ObsGeom Set Filter Metric
open scoped Topology
noncomputable section
namespace OSG.Ring
variable {n : ℕ}

theorem restrict (h a b : V3) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (e : aligned h (u • a) (v • b)) : aligned h a b := by
  simp only [aligned,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at e
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp e.1).resolve_left hu.ne')).resolve_left hv.ne',
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right e.2 hv) hu⟩

theorem transform (h a b : V3) (A : M3) (ha : Proper A) (e : aligned h a b) :
    aligned (A *ᵥ h) (A *ᵥ a) (A *ᵥ b) := by
  simpa only [aligned,ro_cross_transport ha,proper_dot ha] using
    (show aligned (A *ᵥ h) (A *ᵥ a) (A *ᵥ b) ↔ aligned h a b from by
      simp only [aligned,ro_cross_transport ha,proper_dot ha]).mpr e

theorem force_roll (R Q : M3) (hr : Proper R) (hq : roll Q) (h : V3)
    (hh : h ⬝ᵥ h = 1) (he : ∀ j, aligned h (R *ᵥ normRay (W *ᵥ d j))
      (normRay (Q *ᵥ (W *ᵥ d j)))) : R = Q := by
  have hw : Proper W := basis_checked.1
  let A := Wᵀ * Qᵀ
  have ha : Proper A := Pose.product _ _ (proper_transpose hw) (proper_transpose hq.1)
  have hc : A * (Q * W) = 1 := by
    simp only [A,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ Q,hq.1.1,Matrix.one_mul,hw.1]
  have hz : A * R * W = 1 := by
    refine unique _ (Pose.product _ _ (Pose.product _ _ ha hr) hw)
      (A *ᵥ h) (by rw [proper_dot ha,hh]) ?_
    intro v hv
    obtain ⟨j,rfl⟩ := listed _ hv
    have hg := he j
    unfold normRay at hg
    rw [mulVec_smul,hq.2] at hg
    have hp := inv_pos.mpr (positive j)
    have hi := transform _ _ _ A ha (restrict _ _ _ _ _ hp hp hg)
    rw [mulVec_mulVec _ Q,mulVec_mulVec _ A (Q * W),hc,one_mulVec] at hi
    rw [← mulVec_mulVec _ (A * R) W,← mulVec_mulVec _ A R]
    exact hi
  have eq : A * (R * W) = A * (Q * W) := by rw [← Matrix.mul_assoc,hz,hc]
  have hu := congrArg (fun X : M3 => Aᵀ * X * Wᵀ) eq
  simpa only [← Matrix.mul_assoc,ha.1,Matrix.one_mul,Matrix.mul_assoc R W,Matrix.mul_assoc Q W,
    Matrix.mul_eq_one_comm.mp hw.1,Matrix.mul_one] using hu

theorem prefix_cont (m : ℕ) : Continuous (fun z : Wits n => prefixR (rel z) m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases h : m < n
    · simp only [prefixR,dif_pos h]
      exact Continuous.matrix_mul (continuous_matrix fun i j => by simp [rel];fun_prop) ih
    · simpa only [prefixR,dif_neg h] using ih

theorem cross_cont {X : Type} [TopologicalSpace X] {a b : X → V3}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => a x ⨯₃ b x) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

theorem closed : IsClosed {q : Data n × Wits n | relaxed q.1 q.2} := by
  simp only [relaxed,Set.setOf_and,Set.setOf_forall]
  refine (isClosed_eq ((prefix_cont n).comp continuous_snd) continuous_const).inter
    (isClosed_iInter fun i => ?_)
  have hr : Continuous (fun q : Data n × Wits n => rel q.2 i) :=
    continuous_matrix fun _ _ => by simp [rel];fun_prop
  have hh : Continuous (fun q : Data n × Wits n => (q.2 i).2) := by fun_prop
  have hp : IsClosed {q : Data n × Wits n | Proper (rel q.2 i)} :=
    (isClosed_eq (hr.matrix_transpose.matrix_mul hr) continuous_const).inter
      (isClosed_eq hr.matrix_det continuous_const)
  refine hp.inter ((isClosed_eq (hh.dotProduct hh) continuous_const).inter (isClosed_iInter fun j => ?_))
  have ha := hr.matrix_mulVec (B := fun q => q.1 i j false) (by fun_prop)
  have hb : Continuous (fun q : Data n × Wits n => q.1 i j true) := by fun_prop
  exact (isClosed_eq (hb.dotProduct (cross_cont hh ha)) continuous_const).inter
    (isClosed_le continuous_const ((cross_cont hh ha).dotProduct (cross_cont hh hb)))

theorem bound (x : V3) (h : x ⬝ᵥ x = 1) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hv : x i * x i ≤ 1 := h ▸ (show x i*x i ≤ x ⬝ᵥ x from
    Finset.single_le_sum (f := fun j => x j*x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem in_ball (Y : Data n) (z : Wits n) (h : relaxed Y z) : z ∈ closedBall 0 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun j => bound _ ?_,bound _ (h.2 i).2.1⟩
  have he := Matrix.mul_eq_one_comm.mp (h.2 i).1.1
  exact (congrArg (fun M : M3 => M j j) he).trans (Matrix.one_apply_eq j)

theorem limit (Y : Data n) (hy : Y ∈ closure {Z | legal Z}) : ∃ z, relaxed Y z := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose z hz using fun i => relax _ (hu i)
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall 0 1).tendsto_subseq (fun k => in_ball _ _ (hz k))
  exact ⟨w,closed.mem_of_tendsto ((ht.comp hφ.tendsto_atTop).prodMk_nhds hw)
    (Eventually.of_forall fun k => hz (φ k))⟩
end OSG.Ring
