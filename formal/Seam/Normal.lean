import Seam.Rig
/-! Reducing an annihilating motion in the equal-depth rig. -/
noncomputable section
namespace Seam

theorem image_velocity (v x y a h o jx jy bx Xb Yb : ℝ) :
    (1+v)/2*a+o*(jx+v*jy)+bx+(x+v*y)*(Xb+v*Yb-(1+v)*h/2) =
    (a/2+o*jx+bx+x*(Xb-h/2))+
    v*(a/2+o*jy+x*(Yb-h/2)+y*(Xb-h/2))+v^2*(y*(Yb-h/2)) := by ring

theorem normal_polynomial (p q d y a b c : ℝ) :
    (d-q*y)*(a+p*b+p^2*c)-(d-p*y)*(a+q*b+q^2*c) =
    (p-q)*(d*(b+(p+q)*c)+y*(a-p*q*c)) := by ring

theorem residual_difference (C e e' V : ℝ) :
    (C-e)*V-(C-e')*V=(e'-e)*V := by ring

theorem affine_coefficient {a b s t : ℝ} (h : s ≠ t)
    (hs : a+s*b=0) (ht : a+t*b=0) : a=0 ∧ b=0 := by
  have hb : (s-t)*b=0 := by linarith
  have z := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr h)
  rw [z,mul_zero,add_zero] at hs
  exact ⟨hs,z⟩

theorem centered_odd (x y u v : ℝ) :
    ((x-y)*(u-v)-(-x-y)*(-u-v))/2= -x*v-y*u := by ring

theorem centered_even (x y u v : ℝ) :
    ((x-y)*(u-v)+(-x-y)*(-u-v))/2-(-y)*(-v)= x*u := by ring

theorem span_test {x y u v a b : ℝ} (h : x*v-y*u ≠ 0)
    (hx : a*x=b*u) (hy : a*y=b*v) : a=0 := by
  have hh : a*(x*v-y*u)=0 := by
    linear_combination v*hx-u*hy
  exact (mul_eq_zero.mp hh).resolve_right h

theorem center_substitution (X P T B C h : ℝ) :
    (T*C-P/2)*X-(h-P*X)/2=T*C*X-h/2 ∧
    (B-P/2)*X-(h-P*X)/2=B*X-h/2 := by
  constructor <;> ring

theorem reduced_motion (S T n o gamma delta Uc Ub Bb cb jb
    C2 B2 l : ℝ) (h : C2-n*B2=1/2) (hp : cb=0) :
    (Uc/2+o*jb+gamma*T*C2+(delta+S*gamma)*cb)+
    n*(Ub/2+Bb-o*T*jb+delta*T*cb-T*gamma*B2)-
    (l-delta+T*gamma)/2 =
    (Uc+n*Ub)/2+n*Bb+(1-n*T)*o*jb-l/2+delta/2 := by
  rw [hp]
  linear_combination gamma*T*h

def finalTest (n ux uy bx by' o l h x y s t T : ℝ) :=
    ((x+n*s)*ux+(y+n*t)*uy)/2+(n*s+T*x/2)*bx+(n*t+T*y/2)*by'+
    (1-n*T)*o*(-x*t+y*s)-l/2-h/4

theorem last_rigidity {n ux uy bx by' o l h : ℝ}
    (test : ∀ x y s t T : ℝ, x^2+y^2-n*(s^2+t^2)=1/2 →
     x*s+y*t=0 → finalTest n ux uy bx by' o l h x y s t T=0)
    (x y s t : ℝ) (h1 : x^2+y^2-n*(s^2+t^2)=1/2) (h2 : x*s+y*t=0)
    (h3 : -x*t+y*s ≠ 0) :
    ux=0 ∧ uy=0 ∧ bx=0 ∧ by'=0 ∧ o=0 ∧ h= -2*l := by
  have a := test (1/2) (1/2) 0 0 0 (by norm_num) (by norm_num)
  have b := test (1/2) (-1/2) 0 0 0 (by norm_num) (by norm_num)
  have c := test (-1/2) (-1/2) 0 0 0 (by norm_num) (by norm_num)
  have d := test (1/2) (1/2) 0 0 1 (by norm_num) (by norm_num)
  have e := test (1/2) (-1/2) 0 0 1 (by norm_num) (by norm_num)
  unfold finalTest at a b c d e
  have hu : ux=0 := by linarith
  have hv : uy=0 := by linarith
  have hf : bx=0 := by linarith
  have hg : by'=0 := by linarith
  have hl : h= -2*l := by linarith
  refine ⟨hu,hv,hf,hg,?_,hl⟩
  have f := test x y s t 0 h1 h2
  unfold finalTest at f
  rw [hu,hv,hf,hg,hl] at f
  have he : o*(-x*t+y*s)=0 := by linarith
  exact (mul_eq_zero.mp he).resolve_right h3

end Seam
