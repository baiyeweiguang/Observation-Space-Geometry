import Observable.Access
namespace Observable
noncomputable section
open Finset
variable {I : Type*}

theorem align_path (n : ℕ) (p a : ℕ → ℝ) (d : ℝ)
    (h : ∀ j,j<n → p (j+1)-p j=a j*d) :
    p n-p 0=(∑ j ∈ range n,a j)*d := by
  rw [sum_mul,← sum_range_sub (f := p) n]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem ray_budget (a : Finset I) (l w : I → ℝ) (s : ℝ) (hs : 0<s)
    (hl : ∀ i ∈ a,0≤l i) (hw : ∀ i ∈ a,s≤w i) :
    ∑ i ∈ a,l i ≤ (∑ i ∈ a,l i*w i)/s := by
  rw [le_div_iff₀ hs, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi) (hl i hi)

theorem path_error (a : Finset I) (l w : I → ℝ) (d e : ℝ)
    (hl : ∀ i ∈ a,0≤l i) (hw : ∀ i ∈ a,|w i-d|≤e) :
    |(∑ i ∈ a,l i*w i)-(∑ i ∈ a,l i)*d|≤(∑ i ∈ a,l i)*e := by
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (hl i hi)]
  exact mul_le_mul_of_nonneg_left (hw i hi) (hl i hi)

theorem half_ray {l m a b : ℝ} (hl : 0≤l) (hm : 0≤m) (ha : 0<a) (hb : 0<b)
    (h : l*a= -m*b) : l=0 ∧ m=0 := by
  have x := mul_nonneg hl ha.le
  have y := mul_nonneg hm hb.le
  constructor
  · exact (mul_eq_zero.mp (by linarith : l*a=0)).resolve_right ha.ne'
  · exact (mul_eq_zero.mp (by linarith : m*b=0)).resolve_right hb.ne'

theorem triangle_scales {u v x y a b c : ℝ} (h : u*y-v*x≠0)
    (p : (a-c)*u+(b-c)*x=0) (q : (a-c)*v+(b-c)*y=0) :
    a=c ∧ b=c := by
  have i : (a-c)*(u*y-v*x)=0 := by linear_combination y*p-x*q
  have j : (b-c)*(u*y-v*x)=0 := by linear_combination u*q-v*p
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_right h),
    sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_right h)⟩

theorem collinear_spokes (t r a k : I → ℝ) (u v : ℝ)
    (h : ∀ i, r i=u+k i*t i) (hy : ∀ i,a i=v+k i)
    (par : ∀ i j,a i=a j) (p q : I) (hne : r p≠r q)
    (hp : 0≤k p) : ∃ s : ℝ,0<s ∧ ∀ i,r i=u+s*t i := by
  have eq (i : I) : k i=k p := by linarith [hy i,hy p,par i p]
  have nz : k p≠0 := by
    intro z
    apply hne
    rw [h p,h q,eq q,z,zero_mul,zero_mul]
  exact ⟨k p,lt_of_le_of_ne hp (Ne.symm nz),fun i => by rw [h i,eq i]⟩

theorem shared_scale {a b c d x y : ℝ} (h : x≠y)
    (p : a*x+c=b*x+d) (q : a*y+c=b*y+d) : a=b := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b)*(x-y)=0 by linarith)).resolve_right
  exact sub_ne_zero.mpr h

end
end Observable
