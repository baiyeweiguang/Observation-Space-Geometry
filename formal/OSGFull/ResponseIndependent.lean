import OSGFull.ResponsePoles
import OSGFull.AxialBase
import OSGFull.LegMin
noncomputable section
open Finset OSG.Axial
namespace OSG.Responses
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem real_clear {p : ℝ} (hp : 0 < p) (a c : ι → ℝ) (t : ℝ)
    (h : ∑ i, c i / divisor p (a i) t = 0) : (cleared p a c).eval (t:ℂ) = 0 := by
  rw [eval_cleared]
  simp_rw [real_eval]
  have he : ∑ i, c i * ∏ j ∈ univ.erase i, divisor p (a j) t = 0 := by
    let f := fun j => divisor p (a j) t
    have hf (i) : f i ≠ 0 := by unfold f divisor;positivity
    calc
      _ = (∑ i, c i / f i) * ∏ j, f j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_prod_erase univ f (mem_univ i),← mul_assoc,div_mul_cancel₀ _ (hf i)]
      _ = 0 := by change ∑ i, c i / f i = 0 at h; rw [h,zero_mul]
  exact_mod_cast he

def scale (p a : ℝ) := p*a^2/(1-(1/8)*a)^2

omit [DecidableEq ι] in
theorem divide {p : ℝ} (a c : ι → ℝ) (t : ℝ) (ht : 1/8 < t)
    (h : ∑ i, c i * response p (a i) t = 0) :
    ∑ i, (c i * scale p (a i)) / divisor p (a i) t = 0 := by
  apply (mul_eq_zero.mp (show (∑ i, c i * scale p (a i) / divisor p (a i) t) * (t-1/8)^2 = 0 from ?_)).resolve_right
    (pow_ne_zero _ (sub_ne_zero.mpr ht.ne'))
  rw [← h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by unfold response scale divisor; ring

theorem no_relation {p : ℝ} (hp : 0 < p) (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Ioo 1 2) (hi : Function.Injective a) (c : ι → ℝ)
    (h : ∀ t ∈ Set.Ioo (1/8:ℝ) (1/4), ∑ i, c i * response p (a i) t = 0) :
    c = 0 := by
  let k := fun i => c i * scale p (a i)
  have hz : cleared p a k = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioo_infinite (by norm_num : (1/8:ℝ) < 1/4)).image
      Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    exact real_clear hp a k t (divide a c t ht.1 (h t ht))
  have hp' (i) : 0 < a i := lt_trans one_pos (ha i).1
  funext i
  have hs : 0 < scale p (a i) :=
    div_pos (mul_pos hp (sq_pos_of_pos (hp' i))) (sq_pos_of_pos (by linarith [(ha i).2]))
  exact (mul_eq_zero.mp (independent hp a hp' hi k hz i)).resolve_right hs.ne'

end OSG.Responses
