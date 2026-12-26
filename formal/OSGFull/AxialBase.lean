import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial

def H (p a t r : ℝ) :=
  p*(t*r-(1/8)*a)^2 / ((1-(1/8)*a)^2*(1+p*(1-t*r)^2))

def loss (p A a t s r : ℝ) := A*(r-a)^2 + s*H p a t r

def response (p a t : ℝ) :=
  p*a^2/(1-(1/8)*a)^2 * ((t-1/8)^2 / (1+p*(1-a*t)^2))

def window : Set ℝ := Icc (1/8) (1/4)
def box : Set ℝ := Icc (3/4) (9/4)

theorem H_response (p a t : ℝ) : H p a t a = response p a t := by
  unfold H response
  rw [show t*a-1/8*a = a*(t-1/8) by ring,mul_comm t a]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem H_nonneg (p a t r : ℝ) (hp : 0 < p) : 0 ≤ H p a t r := by
  unfold H
  positivity

theorem H_smooth (p a : ℝ) (hp : 0 < p) (ha : a < 2) :
    ContDiff ℝ ω (fun z : ℝ × ℝ => H p a z.1 z.2) := by
  have hn : 0 < 1-(1/8:ℝ)*a := by linarith
  unfold H
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro x; positivity

def surface (p A a : ℝ) (z : (ℝ × ℝ) × ℝ) := loss p A a z.1.1 z.1.2 z.2

theorem surface_smooth (p A a : ℝ) (hp : 0 < p) (ha : a < 2) :
    ContDiff ℝ ω (surface p A a) := by
  have he : ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℝ => H p a z.1.1 z.2) :=
    (H_smooth p a hp ha).comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) (by fun_prop)
  unfold surface loss
  exact ContDiff.add (by fun_prop) (ContDiff.mul (by fun_prop) he)

theorem loss_smooth (p A a t s : ℝ) (hp : 0 < p) (ha : a < 2) :
    ContDiff ℝ ω (loss p A a t s) :=
  (surface_smooth p A a hp ha).comp (f := fun r : ℝ => ((t,s),r)) (by fun_prop)

theorem box_exists (p A a t s : ℝ) (hp : 0 < p) (ha : a < 2) :
    ∃ r ∈ box, IsMinOn (loss p A a t s) box r :=
  isCompact_Icc.exists_isMinOn ⟨1,by norm_num [box]⟩
    (loss_smooth p A a t s hp ha).continuous.continuousOn

def optimum (p A a t s : ℝ) : ℝ := by
  classical
  exact if h : 0 < p ∧ a < 2 then (box_exists p A a t s h.1 h.2).choose else a

def value (p A a t s : ℝ) := loss p A a t s (optimum p A a t s)

theorem optimum_spec (p A a t s : ℝ) (hp : 0 < p) (ha : a < 2) :
    optimum p A a t s ∈ box ∧ IsMinOn (loss p A a t s) box (optimum p A a t s) := by
  rw [optimum,dif_pos ⟨hp,ha⟩]
  exact (box_exists p A a t s hp ha).choose_spec

end OSG.Axial
