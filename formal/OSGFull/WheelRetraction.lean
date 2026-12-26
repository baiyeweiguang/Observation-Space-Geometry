import OSGFull.QuatCover
open Matrix ObsGeom OSG.Packing Filter Topology
noncomputable section
namespace OSG.Wheel

/-- The trace and three signed differences recover 4 q₀ q from a unit quaternion. -/
def traceQ (a : Fin 3 → V3) : Quat.Q4 :=
  ![1 + a 0 0 + a 1 1 + a 2 2, a 2 1 - a 1 2, a 0 2 - a 2 0, a 1 0 - a 0 1]

def rotV (v : V3) : Fin 3 → V3 := fun i j =>
  Quat.rotation (Quat.seed v) i j / normSq (Quat.seed v)

def backV (a : Fin 3 → V3) : V3 := fun i => traceQ a i.succ / traceQ a 0

theorem rotV_zero : rotV 0 = (fun i j => (1:M3) i j) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotV,Quat.rotation,Quat.seed,normSq,Fin.sum_univ_succ]

theorem rotV_proper (v : V3) : Proper (Matrix.of (rotV v)) := by
  have ha := Quat.seed_pos v
  obtain ⟨u,hu,he⟩ := Quat.normalize (Quat.seed v) ha
  have e : Matrix.of (rotV v) = Quat.rotation u := by
    ext i j
    rw [Matrix.of_apply,rotV,he,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ha.ne']
  rw [e]
  exact Quat.proper u hu

theorem rotV_contDiff : ContDiff ℝ 1 rotV := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h : ContDiff ℝ 1 (fun v => Quat.rotation (Quat.seed v) i j) := by
    fin_cases i <;> fin_cases j <;> simp [Quat.rotation,Quat.seed] <;> fun_prop
  have d : ContDiff ℝ 1 (fun v => normSq (Quat.seed v)) := by
    simp [normSq,Quat.seed,Fin.sum_univ_succ];fun_prop
  exact h.div d (fun v => (Quat.seed_pos v).ne')

theorem rotV_smooth : ContDiffAt ℝ 1 rotV 0 := rotV_contDiff.contDiffAt

theorem trace_identity (q : Quat.Q4) (hq : normSq q = 1) :
    traceQ (fun i j => Quat.rotation q i j) = (4*q 0) • q := by
  simp [normSq,Fin.sum_univ_succ] at hq
  funext i
  fin_cases i <;> simp [traceQ,Quat.rotation] <;> linarith

theorem trace_seed (v : V3) :
    traceQ (rotV v) = (4 / normSq (Quat.seed v)) • Quat.seed v := by
  have h := Quat.seed_pos v
  funext i
  fin_cases i <;> simp only [traceQ,rotV,Pi.smul_apply,smul_eq_mul] <;>
    simp [Quat.rotation,Quat.seed] at h ⊢ <;> field_simp <;>
    simp [normSq,Fin.sum_univ_succ] <;> ring

theorem backV_rotV (v : V3) : backV (rotV v) = v := by
  have h := Quat.seed_pos v
  have hn : 4 / normSq (Quat.seed v) ≠ 0 := by positivity
  funext i
  rw [backV,trace_seed,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show Quat.seed v 0 = 1 by rfl,mul_one,mul_div_cancel_left₀ _ hn]
  fin_cases i <;> rfl

theorem rotV_left : ∀ᶠ v in 𝓝 (0:V3), backV (rotV v) = v :=
  Eventually.of_forall backV_rotV

theorem trace_smooth (i : Fin 4) : ContDiff ℝ 1 (fun a => traceQ a i) := by
  fin_cases i <;> simp [traceQ] <;> fun_prop

theorem trace_nonzero : traceQ (fun i j => (1:M3) i j) 0 ≠ 0 := by
  norm_num [traceQ]

theorem backV_smooth : ContDiffAt ℝ 1 backV (fun i j => (1:M3) i j) :=
  contDiffAt_pi.mpr fun i =>
    (trace_smooth i.succ).contDiffAt.div (trace_smooth 0).contDiffAt trace_nonzero

theorem backV_seed (a : Fin 3 → V3) (q : Quat.Q4) (ht : traceQ a = (4*q 0) • q)
    (hn : q 0 ≠ 0) : Quat.seed (backV a) = (q 0)⁻¹ • q := by
  funext i
  fin_cases i <;> simp [Quat.seed,backV,ht] <;> field_simp

theorem rotV_right : ∀ᶠ a in 𝓝 (fun i j => (1:M3) i j),
    Proper (Matrix.of a) → rotV (backV a) = a := by
  filter_upwards [(trace_smooth 0).continuous.continuousAt.eventually_ne trace_nonzero] with a ha h
  obtain ⟨q,hq,he⟩ := Quat.cover (Matrix.of a) h
  have ht : traceQ a = (4*q 0) • q := by
    have e := trace_identity q hq
    rw [he] at e
    exact e
  have hn : q 0 ≠ 0 := by
    intro hz
    apply ha
    simp [ht,hz]
  have hs : normSq ((q 0)⁻¹ • q) = ((q 0)⁻¹)^2 := by
    have e : normSq ((q 0)⁻¹ • q) = ((q 0)⁻¹)^2 * normSq q := by
      simp [normSq,Finset.mul_sum,mul_pow]
    rw [e,hq,mul_one]
  funext i j
  rw [rotV,backV_seed a q ht hn,Quat.homogeneous,he,Matrix.smul_apply,
    smul_eq_mul,Matrix.of_apply,hs,mul_div_cancel_left₀ _ (by positivity)]

end OSG.Wheel
