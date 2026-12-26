import OSGFull.HingeScene
import Mathlib.Data.Real.Sqrt
noncomputable section
open ObsGeom Matrix Set Filter
open scoped Topology
namespace OSG.Hinge

theorem sided {a r x y z : ℝ} {p C f : V3} {R : M3} (hr : Proper R)
    (h : R *ᵥ (p-C) = z • (![x,y,1] : V3)) (hz : 0 < z)
    (hp : 0 < edgeMargin (R *ᵥ f) a 0 r r) (hx : |x-a| ≤ r) (hy : |y| ≤ r) :
    0 < f ⬝ᵥ (p-C) := by
  have he := box_margin (R *ᵥ f) a 0 x y r r hx (by simpa using hy)
  rw [← proper_dot hr,h,dotProduct_smul,smul_eq_mul,vec3_dotProduct]
  change 0 < z * (_ * x + _ * y + _ * 1)
  rw [mul_one]
  exact mul_pos hz (hp.trans_le he)

theorem margin_cont {R : B → M3} (c : Continuous R) (f : V3) (a r : ℝ) :
    Continuous (fun b => edgeMargin (R b *ᵥ f) a 0 r r) := by
  have h : Continuous (fun b => R b *ᵥ f) := c.matrix_mulVec continuous_const
  have g := continuous_pi_iff.mp h
  unfold edgeMargin affineScore
  exact (((((g 0).mul continuous_const).add ((g 1).mul continuous_const)).add
    (g 2)).sub ((g 0).abs.mul continuous_const)).sub ((g 1).abs.mul continuous_const)

theorem stable {s a t : ℝ} (hs : s-a ≤ 1) (ht : t < value s a) :
    ∀ᶠ b in 𝓝 (atPose s), ∀ q, legal b q → t < cost a q := by
  rcases lt_or_ge t 0 with h|h
  · exact Eventually.of_forall fun _ q _ => h.trans_le (by unfold cost; positivity)
  let r := Real.sqrt t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = t := Real.sq_sqrt h
  have hd : a+r < s := by
    by_contra! hc
    have hh : max (s-a) 0 ≤ r := max_le (by linarith) hr
    exact ht.not_ge ((pow_le_pow_left₀ (le_max_right _ _) hh 2).trans_eq hr2)
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  let f : V3 := ![-1,0,c]
  have h₁ : 0 < edgeMargin ((atPose s).1.1 *ᵥ f) a 0 r r := by
    simp [atPose,f,edgeMargin,affineScore];linarith
  have h₂ : 0 < edgeMargin ((atPose s).2.1 *ᵥ (-f)) (a+2) 0 r r := by
    simp [atPose,f,edgeMargin,affineScore];linarith
  have h₃ : f ⬝ᵥ ((atPose s).2.2-(atPose s).1.2) < 0 := by
    simp [atPose,f];linarith
  have g : Continuous (fun b : B => f ⬝ᵥ (b.2.2-b.1.2)) :=
    continuous_const.dotProduct (continuous_snd.snd.sub continuous_fst.snd)
  filter_upwards [(margin_cont continuous_fst.fst f a r).continuousAt.eventually (lt_mem_nhds h₁),
    (margin_cont continuous_snd.fst (-f) (a+2) r).continuousAt.eventually (lt_mem_nhds h₂),
    g.continuousAt.eventually (gt_mem_nhds h₃)] with b he hg hn q hq
  obtain ⟨r₁,r₂,hz,hw,eq₁,eq₂⟩ := hq
  by_contra! hf
  have small (x : ℝ) (hx : x^2 ≤ t) : |x| ≤ r := by
    by_contra! hk
    nlinarith [sq_abs x]
  unfold cost at hf
  have nx := sq_nonneg (q.x-a)
  have ny := sq_nonneg q.y
  have nu := sq_nonneg (q.u-(a+2))
  have nv := sq_nonneg q.v
  have p := sided r₁ eq₁ hz (f := f) (a := a) (r := r) he
    (small _ (by linarith)) (small _ (by linarith))
  have k := sided r₂ eq₂ hw (f := -f) (a := a+2) (r := r) hg
    (small _ (by linarith)) (small _ (by linarith))
  rw [neg_dotProduct,dotProduct_sub] at k
  rw [dotProduct_sub] at p
  change f ⬝ᵥ (b.2.2-b.1.2) < 0 at hn
  rw [dotProduct_sub] at hn
  linarith

end OSG.Hinge
