import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith

/-! Two optical axes n=(0,0,1) and m=(s,0,c) in their epipolar frame.
    Corrections use orthonormal transverse bases. -/
noncomputable section
namespace ObsGeom

def roOK (a b s c x y z u v w t : ℝ) : Prop :=
  a*u - b*c*w = x ∧ a*v - b*t = y ∧ b*s*w = z

def roGram (a b s c x y z : ℝ) :=
  (z/b)^2 + ((s*x+c*z)/a)^2 + (s*y)^2

theorem ro_split (a b v t : ℝ) :
    (a*v-b*t)^2 + (b*v+a*t)^2 = (a^2+b^2)*(v^2+t^2) := by ring

theorem ro_loss {a b s c x y z u v w t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : a^2+b^2=1)
    (h : roOK a b s c x y z u v w t) :
    s^2*(u^2+v^2+w^2+t^2) =
    roGram a b s c x y z + (s*(b*v+a*t))^2 := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  unfold roGram
  have h1 : b*s*w/b = s*w := by field_simp
  have h2 : (s*(a*u-b*c*w)+c*(b*s*w))/a = s*u := by field_simp; ring
  rw [h1,h2]
  have hh := ro_split a b v t
  rw [hn,one_mul] at hh
  linarith [congrArg (fun q : ℝ => s^2*q) hh]

theorem ro_construct {a b s c : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hn : a^2+b^2=1) (x y z : ℝ) :
    ∃ u v w t, roOK a b s c x y z u v w t ∧ b*v+a*t = 0 := by
  refine ⟨(s*x+c*z)/(a*s),a*y,z/(b*s),-b*y,⟨?_,?_,?_⟩,?_⟩
  · field_simp
    ring
  · linarith [congrArg (fun q : ℝ => q*y) hn]
  · field_simp
  · ring

theorem ro_minimum {a b s c : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hn : a^2+b^2=1) (x y z d : ℝ) :
    (∃ u v w t, roOK a b s c x y z u v w t ∧ u^2+v^2+w^2+t^2 ≤ d) ↔
    roGram a b s c x y z ≤ s^2*d := by
  constructor
  · rintro ⟨u,v,w,t,h,k⟩
    have H := mul_le_mul_of_nonneg_left k (sq_nonneg s)
    rw [ro_loss ha hb hn h] at H
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) H
  · intro h
    obtain ⟨u,v,w,t,hw,h0⟩ := ro_construct ha hb hs hn (c:=c) x y z
    refine ⟨u,v,w,t,hw, (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp ?_⟩
    rw [ro_loss ha hb hn hw,h0]
    simpa using h

/- In the common frame, each of the three numerator terms is at most
    bilinear in R and T after using the cross-product transport identity. -/
open Matrix

theorem ro_dot (a b l : ℝ) (p q T n m : V3) :
    m ⬝ᵥ (l • T - a • p + b • q) =
      l*(m ⬝ᵥ T) - a*(m ⬝ᵥ p) + b*(m ⬝ᵥ q) ∧
    (n ⨯₃ m) ⬝ᵥ (l • T - a • p + b • q) =
      l*((n ⨯₃ m) ⬝ᵥ T) - a*((n ⨯₃ m) ⬝ᵥ p) + b*(n ⬝ᵥ (m ⨯₃ q)) := by
  constructor <;> simp [dotProduct,Fin.sum_univ_three,crossProduct] <;> ring

theorem ro_cross_transport {R : M3} (hr : Proper R) (n q : V3) :
    (R *ᵥ n) ⨯₃ (R *ᵥ q) = R *ᵥ (n ⨯₃ q) := by
  have h : ∀ x : V3, x ⬝ᵥ ((R *ᵥ n) ⨯₃ (R *ᵥ q)) = x ⬝ᵥ (R *ᵥ (n ⨯₃ q)) := by
    intro x
    have u := proper_volume hr n q (Rᵀ *ᵥ x)
    have v := proper_dot hr (Rᵀ *ᵥ x) (n ⨯₃ q)
    have e : R *ᵥ (Rᵀ *ᵥ x) = x := by
      rw [mulVec_mulVec,Matrix.mul_eq_one_comm.mp hr.1,one_mulVec]
    rw [e] at u v
    exact u.trans v.symm
  funext i
  simpa using h (Pi.single i 1)

end ObsGeom
