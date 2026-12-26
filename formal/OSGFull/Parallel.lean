import OSGFull.LeviCivita
import OSGFull.Integral
open Matrix Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace OSG.Flow
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

def trajectoryError (f : X n → X m) (x : ℝ → X n) (y v : X m) (k r : ℝ) :=
  covH f y v r (x r) *ᵥ deriv x r - b f v (x r) + k • G f y v (r,x r)

theorem error_cont {f : X n → X m} {x : ℝ → X n} {r : ℝ} (y v : X m) (k : ℝ)
    (hf : ContDiffAt ℝ 2 f (x r)) (hx : ContDiffAt ℝ 1 x r)
    (hi : Function.Injective (J f (x r)).mulVec) :
    ContinuousAt (trajectoryError f x y v k) r := by
  classical
  have hj : ContinuousAt (fun s => J f (x s)) r :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i =>
      (smoothJ₂ (a := (r,x r)) hf j i).continuousAt.comp (f := x) hx.continuousAt
  have hk : ContinuousAt (fun s => K f (x s)) r := by
    refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i =>
      continuousAt_pi.mpr fun l => ?_
    have h := ((smoothJ₂ (a := (r,x r)) hf j i).fderiv_right
      (m := 0) (by norm_num)).continuousAt
    exact (h.clm_apply (continuousAt_const (y := (Pi.single l (1:ℝ) : X n)))).comp (f := x) hx.continuousAt
  have hp : ((J f (x r))ᵀ * J f (x r)).PosDef := by
    simpa using (Matrix.PosDef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same hi
  have hinv : ContinuousAt (fun s => ((J f (x s))ᵀ * J f (x s))⁻¹) r := by
    have hc : Continuous (fun U : Matrix m n ℝ => Uᵀ * U) :=
      continuous_id.matrix_transpose.matrix_mul continuous_id
    exact (inv_cont _ hp.isUnit).comp (f := fun s => (J f (x s))ᵀ * J f (x s))
      (hc.continuousAt.comp hj)
  have hd : ContinuousAt (deriv x) r :=
    ((hx.fderiv_right (m := 0) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  have hs : ContinuousAt (fun s => residual f y v s (x s)) r :=
    (hf.continuousAt.comp hx.continuousAt).sub
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have h : Continuous (fun z : Matrix m n ℝ × Matrix n n ℝ × X m × X n × (m → Matrix n n ℝ) =>
      Path.hessian z.1 z.2.2.2.2 (z.2.2.1 - (z.1*z.2.1*z.1ᵀ) *ᵥ z.2.2.1) *ᵥ z.2.2.2.1 -
      z.1ᵀ *ᵥ v + k • (z.1ᵀ *ᵥ z.2.2.1)) := by
    have hn : Continuous (fun z : Matrix m n ℝ × Matrix n n ℝ × X m × X n × (m → Matrix n n ℝ) => z.2.2.1) :=
      continuous_snd.snd.fst
    refine Continuous.add (Continuous.sub (Continuous.matrix_mulVec ?_ continuous_snd.snd.snd.fst)
      (continuous_fst.matrix_transpose.matrix_mulVec continuous_const))
      (continuous_const.smul (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd.snd.fst))
    have hc := hn.sub (((continuous_fst.matrix_mul continuous_snd.fst).matrix_mul
      continuous_fst.matrix_transpose).matrix_mulVec hn)
    apply continuous_pi fun i => continuous_pi fun l => ?_
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply i |>.comp ((continuous_apply j).comp continuous_fst)).mul
        ((continuous_apply l).comp ((continuous_apply j).comp continuous_fst))).add
        (((continuous_apply j).comp hc).mul ((continuous_apply l).comp
          ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd.snd.snd.snd))))
  exact h.continuousAt.comp (f := fun s => (J f (x s), ((J f (x s))ᵀ * J f (x s))⁻¹,
    residual f y v s (x s),deriv x s,K f (x s))) (hj.prodMk (hinv.prodMk (hs.prodMk (hd.prodMk hk))))

def parallelTo (f : X n → X m) (x : ℝ → X n) (P : ℝ → Matrix n n ℝ) (t : ℝ) :=
  P t = 1 ∧ ∀ r ∈ uIcc 0 t, ∀ i,
    HasDerivAt (fun s => P s i) (-(gamma f (x r) (deriv x r) *ᵥ P r i)) r

theorem covariant_defect {f : X n → X m} {x : ℝ → X n} {P : ℝ → Matrix n n ℝ}
    (v y : X m) (k t : ℝ) (ε : ℝ → X n)
    (hf : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 2 f (x r))
    (hx : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 1 x r)
    (hi : ∀ r ∈ uIcc 0 t, Function.Injective (J f (x r)).mulVec)
    (hP : parallelTo f x P t)
    (he : ∀ r ∈ uIcc 0 t, covH f y v r (x r) *ᵥ deriv x r =
      b f v (x r) - k • G f y v (r,x r) + ε r)
    (i : n) :
    G f y v (t,x t) i = Real.exp (-k*t) * (P 0 *ᵥ G f y v (0,x 0)) i +
      ∫ r in (0:ℝ)..t, Real.exp (-k*(t-r)) * (P r *ᵥ ε r) i := by
  let g := fun r => G f y v (r,x r)
  let L := fun r => Real.exp (-k*(t-r))
  have hc : ContinuousOn ε (uIcc 0 t) := by
    apply ContinuousOn.congr (f := trajectoryError f x y v k)
      (fun r hr => (error_cont y v k (hf r hr) (hx r hr) (hi r hr)).continuousWithinAt)
    intro r hr
    rw [trajectoryError,he r hr]
    abel
  have hd : ∀ r ∈ uIcc 0 t, HasDerivAt (fun s => L s * (P s *ᵥ g s) i)
      (L r * (P r *ᵥ ε r) i) r := by
    intro r hr
    have hg := law₂ (hf r hr) ((hx r hr).differentiableAt (by norm_num)).hasDerivAt y v
    let M := gamma f (x r) (deriv x r)
    have hp := hP.2 r hr i
    have ha := Curvature.pairing (fun s => P s i) g (-(M *ᵥ P r i))
      (A f y v (r,x r) *ᵥ deriv x r - b f v (x r)) r (hasDerivAt_pi.mp hp) hg
    have hb : -(M *ᵥ P r i) ⬝ᵥ g r +
        P r i ⬝ᵥ (A f y v (r,x r) *ᵥ deriv x r - b f v (x r)) =
        (P r *ᵥ ε r) i - k * (P r *ᵥ g r) i := by
      rw [neg_dotProduct, dotProduct_comm (M *ᵥ _), dotProduct_mulVec,← mulVec_transpose,
        dotProduct_comm (Mᵀ *ᵥ _), neg_add_eq_sub,← dotProduct_sub,sub_right_comm,
        show M = gamma f (x r) (deriv x r) from rfl]
      unfold g
      rw [connection_subtraction,he r hr,dotProduct_sub,dotProduct_add,dotProduct_sub,
        dotProduct_smul,smul_eq_mul]
      change _ = P r i ⬝ᵥ ε r - k * (P r i ⬝ᵥ G f y v (r,x r))
      ring
    rw [hb] at ha
    have hl : HasDerivAt L (L r * k) r := by
      simpa [L] using (((hasDerivAt_id' r).const_sub t).const_mul (-k)).exp
    convert hl.fun_mul ha using 1
    change _ = _ * (P r *ᵥ g r) i + _
    ring
  have hh : ContinuousOn (fun s => L s * (P s *ᵥ ε s) i) (uIcc 0 t) := by
    have hp : ContinuousOn (fun s => P s i) (uIcc 0 t) :=
      fun r hr => (hP.2 r hr i).continuousAt.continuousWithinAt
    have hl : Continuous L := Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    exact hl.continuousOn.mul
      ((continuous_fst.dotProduct continuous_snd).comp_continuousOn (hp.prodMk hc))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hh.intervalIntegrable)
  rw [eq,hP.1,one_mulVec]
  simp [L,g]
end OSG.Flow
