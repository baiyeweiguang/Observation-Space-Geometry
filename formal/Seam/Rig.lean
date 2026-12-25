import Seam.Anchor
import Mathlib.Tactic.LinearCombination
/-! Parallel camera family. Dot products are scalar inputs labelled bb, bc, cc. -/
noncomputable section
namespace Seam

theorem transverse_completion {n v : ℝ} (hn : 0<n) (hv : 0<v) (b c w : ℝ) :
    n*(w-b)^2+(w/v-c)^2 = n*(b-v*c)^2/(1+n*v^2)+
      (n+1/v^2)*(w-(n*v^2*b+v*c)/(1+n*v^2))^2 := by
  have h : 0 < 1+n*v^2 := by positivity
  field_simp
  ring

theorem shift_square {A : ℝ} (hA : 0<A) (D v : ℝ) :
    A*(1+v)^2/4 + D*(1+v) = A/4*(v-(-1-2*D/A))^2-D^2/A := by
  field_simp
  ring

def reduced (n α S bb bc cc v : ℝ) :=
    α*(v-S)^2+n*(bb-2*v*bc+v^2*cc)/(1+n*v^2)

set_option maxHeartbeats 600000 in
theorem two_depths {n : ℝ} (hn : 0<n) (α S T bb bc cc v : ℝ)
    (h1 : bc=α*S*(T-1/n)) (h2 : cc-n*bb=α*(S^2-n*(T-1/n)^2)) :
    reduced n α S bb bc cc v - (α*S^2+n*bb-α*n*T^2) =
       α*n*(v^2-S*v+T)^2/(1+n*v^2) := by
  have hd : 0<1+n*v^2 := by positivity
  unfold reduced
  rw [h1,show cc=n*bb+α*(S^2-n*(T-1/n)^2) by linarith]
  field_simp
  ring

theorem exactly_two {p q n α : ℝ} (hn : 0<n) (ha : 0<α) (v : ℝ) :
    let d := α*n*(v^2-(p+q)*v+p*q)^2/(1+n*v^2)
    0 ≤ d ∧ (d=0 ↔ v=p ∨ v=q) := by
  dsimp
  have hd : 0<1+n*v^2 := by positivity
  rw [show v^2-(p+q)*v+p*q=(v-p)*(v-q) by ring]
  constructor
  · positivity
  simp [div_eq_zero_iff,hd.ne',ha.ne',hn.ne',sub_eq_zero]

theorem optical_wall {A U L D S : ℝ} (hu : U ≠ 0)
    (ha : A=U^2) (hs : S = -1-2*D/A) :
    (A/2+D+U*L=0 ↔ S=2*L/U) := by
  rw [hs,ha]
  field_simp
  constructor <;> intro eq <;> linarith

theorem half_square {u l b : ℝ} (h : l^2-u=b) :
    (l^2+b)^2 = u^2+4*l^2*b := by
  rw [← h]
  ring

set_option maxHeartbeats 800000 in
theorem track_constraints {n : ℝ} (hn : 0<n) (S T d : ℝ) :
    let k := T-1/n
    let r := 1/2+n*d
    let bb := S^2*d+k^2*r
    let cc := S^2*r+(n*k)^2*d
    let bc := S*k*r-S*n*k*d
    bc=1/2*S*k ∧ cc-n*bb=1/2*(S^2-n*k^2) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem optimal_image {n : ℝ} (hn : 0<n) (p q B C : ℝ) :
    let b := (p+q)*B+(p*q-1/n)*C
    let c := (p+q)*C-(n*(p*q)-1)*B
    (n*p^2*b+p*c)/(1+n*p^2)=p*B+p*q*C := by
  dsimp
  have hd : 0<1+n*p^2 := by positivity
  field_simp
  ring

theorem residual_at_root (p q n B C P e : ℝ) :
    p*B+p*q*C-(1+p)*P/2-
      ((p+q)*B+(p*q-1/n)*C-(p+q+1)*P/2+e) =
      C/n-e-q*(B-P/2) := by ring

theorem rational_frame (t n : ℝ) (h : 1-n*t^2 ≠ 0) :
    2*((1+n*t^2)/(2*(1-n*t^2)))^2 - n*2*(t/(1-n*t^2))^2 = 1/2 := by
  field_simp
  ring

end Seam
