import Seam.Anchor
/-! Shared infima, endpoint elimination, and costs on a convex hull. -/
noncomputable section
namespace Seam
open Finset
variable {I U V : Type*}

theorem lower_bound {f : U → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) :
    BddBelow (Set.range f) := by
  refine ⟨a,?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

theorem same_fiber [Nonempty U] {f g : U → ℝ} {e : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ u, |f u-g u| ≤ e) : |iInf f-iInf g| ≤ e := by
  have a : iInf f-e ≤ iInf g := by
    apply le_ciInf
    intro u
    linarith [(abs_le.mp (h u)).2,ciInf_le hf u]
  have b : iInf g-e ≤ iInf f := by
    apply le_ciInf
    intro u
    linarith [(abs_le.mp (h u)).1,ciInf_le hg u]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem combined_error {w x y z a b : ℝ}
    (h : |w-x| ≤ a) (k : |y-z| ≤ b) :
    |(w+y)-(x+z)| ≤ a+b := by
  rw [show w+y-(x+z)=w-x+(y-z) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem concave_profile [Nonempty U] (a b c : U → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : BddBelow (Set.range a))
    (hb : BddBelow (Set.range b)) (h : ∀ u, t*a u+(1-t)*b u ≤ c u) :
    t*iInf a+(1-t)*iInf b ≤ iInf c := by
  apply le_ciInf
  intro u
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (ciInf_le ha u) ht)
    (mul_le_mul_of_nonneg_left (ciInf_le hb u) (sub_nonneg.mpr ht'))) (h u)

theorem vertex_value [Fintype I] [Nonempty U] [Nonempty I]
    (f : U → ℝ) (v : I → U) (hf : BddBelow (Set.range f))
    (h : ∀ u, ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1 ∧
      (∑ i, w i*f (v i)) ≤ f u) :
    iInf f=⨅ i, f (v i) := by
  have hb : BddBelow (Set.range (fun i => f (v i))) :=
    lower_bound (a:=iInf f) (fun i => ciInf_le hf (v i))
  apply le_antisymm
  · exact le_ciInf (fun i => ciInf_le hf (v i))
  apply le_ciInf
  intro u
  obtain ⟨w,hw,hs,hu⟩ := h u
  let m := ⨅ i, f (v i)
  have hm : (∑ i, w i*m) = m := by rw [← sum_mul,hs,one_mul]
  calc
    _ = ∑ i, w i*m := hm.symm
    _ ≤ ∑ i, w i*f (v i) := by
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ciInf_le hb i) (hw i))
    _ ≤ f u := hu

theorem slope_bound {v w V A B D E : ℝ}
    (hv : 0 ≤ v) (hV : v ≤ V) (hA : |A-B| ≤ w) (hD : |D-E| ≤ w) :
    |(A-B)*(1+v)^2/4+(D-E)*(1+v)| ≤ w*((1+V)^2/4+1+V) := by
  have hw : 0 ≤ w := (abs_nonneg _).trans hA
  have r : 1+v ≤ 1+V := by linarith
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+v)^2),
    abs_of_nonneg (by positivity : 0 ≤ 1+v),abs_of_pos (by norm_num : (0:ℝ)<4)]
  have k := mul_le_mul hA (pow_le_pow_left₀ (by positivity) r 2)
    (sq_nonneg (1+v)) hw
  have m := mul_le_mul hD r (by positivity) hw
  linarith

theorem mean_error [Fintype I] (w : I → ℝ) (f : I → ℝ) (a e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (he : ∀ i, |f i-a|≤e) :
    |avg w f-a|≤e := by
  simpa only [anchor_const w hs] using project_error w f (fun _ => a) e hw hs he

theorem shifted_wall {u v a b : ℝ}  :
    min (u+a) (v+b) = (u+a+v+b)/2-|u-v+(a-b)|/2 := by
  rcases le_total (u+a) (v+b) with e|e
  · rw [min_eq_left e,abs_of_nonpos (by linarith : u-v+(a-b) ≤ 0)]
    ring
  rw [min_eq_right e,abs_of_nonneg (by linarith : 0 ≤ u-v+(a-b))]
  ring


def smoothRig (x h : ℝ) := 16-4*(-1+x+h)^2+(16-4*(-1-h)^2)
def hiddenRig (x : ℝ) := 47/2+8*x-4*x^2-2*|x|

theorem point_optimum (s v : ℝ) :
    (1+v)^2+4*s*(1+v)+16=16-4*s^2+(v+1+2*s)^2 := by ring

theorem generated_wall (x : ℝ) :
    min (smoothRig x (-1/4)) (smoothRig x (1/4)) = hiddenRig x := by
  unfold smoothRig hiddenRig
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left (by nlinarith)]
    ring
  rw [abs_of_nonneg h,min_eq_right (by nlinarith)]
  ring

theorem continuous_hiding (x h : ℝ) (hl : -1/4 ≤ h) (hr : h ≤ 1/4) :
    hiddenRig x ≤ smoothRig x h := by
  have hh : 0 ≤ (h+1/4)*(1/4-h) :=
    mul_nonneg (by linarith) (by linarith)
  unfold hiddenRig smoothRig
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ h+1/4 by linarith)]
  rw [abs_of_nonneg hx]
  nlinarith [mul_nonneg hx (show 0 ≤ 1/4-h by linarith)]

theorem wrong_order : 2*(16-4*(1+1/4)^2) < hiddenRig 0 := by
  norm_num [hiddenRig]

end Seam
