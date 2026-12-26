import OSGFull.Chord
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Set Asymptotics Filter Metric
open scoped Topology
namespace OSG.Small
variable {ι X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {e : ι → ℝ}

def rate (l : Filter ι) (e : ι → ℝ) (n : ℕ) (u : ι → X) :=
  u =O[l] (fun t => e t ^ n)

variable {u v : ι → X} {m n : ℕ}
omit [NormedSpace ℝ X] in
theorem rate.plus (a : rate l e n u) (b : rate l e n v) :
    rate l e n (fun t => u t + v t) := IsBigO.add a b

omit [NormedSpace ℝ X] in
theorem rate.minus (a : rate l e n u) (b : rate l e n v) :
    rate l e n (fun t => u t - v t) := IsBigO.sub a b

omit [NormedSpace ℝ X] in
theorem rate.neg (a : rate l e n u) : rate l e n (fun t => -u t) :=
  IsBigO.neg_left a

theorem rate.map (a : rate l e n u) (A : X →L[ℝ] Y) :
    rate l e n (fun t => A (u t)) := (A.isBigO_comp u l).trans a

theorem rate.eval {A : ι → X →L[ℝ] Y} (a : rate l e m A) (b : rate l e n u) :
    rate l e (m+n) (fun t => A t (u t)) := by
  have q : (fun t => A t (u t)) =O[l] (fun t => ‖A t‖ * ‖u t‖) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simpa using (A t).le_opNorm (u t)
  unfold rate at *
  simp only [pow_add]
  exact q.trans (a.norm_left.mul b.norm_left)

omit [NormedSpace ℝ X] in
theorem rate.linear (he : Tendsto e l (𝓝 0)) (h : rate l e 2 u) : rate l e 1 u := by
  refine IsBigO.trans h (IsBigO.of_bound 1 ?_)
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1 from by norm_num)),
    he.eventually (lt_mem_nhds (show (-1:ℝ) < 0 from by norm_num))] with t ht ht'
  simp only [norm_pow,pow_one,one_mul]
  exact pow_le_of_le_one (norm_nonneg _) (abs_le.mpr ⟨ht'.le,ht.le⟩) (by decide)

omit [NormedSpace ℝ X] in
theorem rate.vanish (he : Tendsto e l (𝓝 0)) (h : rate l e 1 u) :
    Tendsto u l (𝓝 0) := IsBigO.trans_tendsto h (by simpa using he)

theorem taylor_pair {f : X → Y} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 ((0,0) : X × X),
      ‖f (a.1+a.2) - f a.1 - fderiv ℝ f 0 a.2‖ ≤ C * ((‖a.1‖+‖a.2‖)*‖a.2‖) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  obtain ⟨K,S,hS,hK⟩ := hd.exists_lipschitzOnWith
  refine ⟨K,?_⟩
  have hm : ∀ᶠ x in 𝓝 (0:X), x ∈ S ∧ DifferentiableAt ℝ f x := by
    filter_upwards [hS,hf.eventually (by simp)] with x hx hx'
    exact ⟨hx,hx'.differentiableAt (by norm_num)⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hm
  have hv : ContinuousAt (fun a : X × X => ‖a.1‖+‖a.2‖) (0,0) := by fun_prop
  filter_upwards [hv.eventually (gt_mem_nhds (show ‖(0:X)‖ + ‖(0:X)‖ < r by simpa))] with a ha
  let R := ‖a.1‖+‖a.2‖
  have hinc (x : X) (hx : x ∈ closedBall (0:X) R) : x ∈ S ∧ DifferentiableAt ℝ f x :=
    hr' ((mem_closedBall.mp hx).trans_lt ha)
  have hb (x : X) (hx : x ∈ closedBall (0:X) R) : ‖fderiv ℝ f x-fderiv ℝ f 0‖ ≤ K*R := by
    apply (hK.norm_sub_le (hinc x hx).1 (mem_of_mem_nhds hS)).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hx
  have hx : a.1 ∈ closedBall (0:X) R := by
    rw [mem_closedBall,dist_zero_right]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hy : a.1+a.2 ∈ closedBall (0:X) R := by
    rw [mem_closedBall,dist_zero_right]
    exact norm_add_le _ _
  simpa only [add_sub_cancel_left,mul_assoc,R] using
    (convex_closedBall (0:X) R).norm_image_sub_le_of_norm_fderiv_le'
      (fun x hx => (hinc x hx).2) hb hx hy
theorem rate.shift {f : X → Y} (hf : ContDiffAt ℝ 2 f 0) (he : Tendsto e l (𝓝 0))
    (hu : rate l e 1 u) (hv : rate l e 1 v) (hn : rate l e n v) :
    rate l e (1+n) (fun t => f (u t+v t)-f (u t)-fderiv ℝ f 0 (v t)) := by
  obtain ⟨C,hC⟩ := taylor_pair hf
  have h := (hu.vanish he).prodMk_nhds (hv.vanish he)
  have hh : (fun t => f (u t+v t)-f (u t)-fderiv ℝ f 0 (v t)) =O[l]
      (fun t => (‖u t‖+‖v t‖)*‖v t‖) := by
    apply IsBigO.of_bound C
    filter_upwards [h.eventually hC] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact ht
  unfold rate at *
  simp only [pow_add]
  exact hh.trans ((hu.norm_left.add hv.norm_left).mul hn.norm_left)

theorem rate.remainder {f : X → Y} (hf : ContDiffAt ℝ 2 f 0) (he : Tendsto e l (𝓝 0))
    (hu : rate l e 1 u) :
    rate l e 2 (fun t => f (u t)-f 0-fderiv ℝ f 0 (u t)) := by
  have hz : rate l e 1 (fun _ => (0:X)) := IsBigO.of_bound 0 (by simp)
  simpa only [zero_add] using hz.shift hf he hu hu
end OSG.Small
