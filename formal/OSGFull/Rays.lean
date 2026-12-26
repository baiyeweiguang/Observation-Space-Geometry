import ObsGeom.RayOblique
import Mathlib.Tactic.FieldSimp
open Matrix ObsGeom Set
noncomputable section
namespace OSG.Rays
def area (n m : V3) := (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m)
def numerator (n m E : V3) (r : ℝ) :=
  (n ⬝ᵥ E)^2 + (m ⬝ᵥ E)^2/r^2 + ((n ⨯₃ m) ⬝ᵥ E)^2/(1+r^2)
def feasible (n m E : V3) (r : ℝ) (U V : V3) :=
  n ⬝ᵥ U = 0 ∧ m ⬝ᵥ V = 0 ∧ r • U - V = E
def energy (U V : V3) := U ⬝ᵥ U + V ⬝ᵥ V

theorem transverse (n m U : V3) (hn : n ⬝ᵥ n = 1) (h : n ⬝ᵥ U = 0) :
    area n m * (U ⬝ᵥ U) = (m ⬝ᵥ U)^2 + ((n ⨯₃ m) ⬝ᵥ U)^2 := by
  have hh := cross_dot_cross (n ⨯₃ m) U (n ⨯₃ m) U
  rw [cross_cross_eq_smul_sub_smul,h,zero_smul,zero_sub,neg_dotProduct,dotProduct_neg,
    neg_neg,smul_dotProduct,dotProduct_smul,hn,dotProduct_comm U (n ⨯₃ m)] at hh
  simp only [smul_eq_mul] at hh
  unfold area
  linarith

theorem remainder (n m U V E : V3) (r : ℝ)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) (hr : 0 < r)
    (hf : feasible n m E r U V) :
    let l := n ⨯₃ m
    area n m * energy U V = numerator n m E r + (l ⬝ᵥ U + r * (l ⬝ᵥ V))^2/(1+r^2) := by
  obtain ⟨hu,hv,rfl⟩ := hf
  have e1 := transverse n m U hn hu
  have e2 := transverse m n V hm hv
  rw [show area m n = area n m by unfold area; rw [← cross_anticomm n m,neg_dotProduct,dotProduct_neg,neg_neg],
    ← cross_anticomm n m,neg_dotProduct,neg_sq] at e2
  dsimp only [energy,numerator]
  rw [mul_add,e1,e2]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,hu,hv,mul_zero,zero_sub,sub_zero,neg_sq]
  have hp : 0 < 1+r^2 := by positivity
  field_simp
  ring

theorem optimal (n m E : V3) (r : ℝ) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hr : 0 < r) (hh : 0 < area n m) :
    ∃ U V, feasible n m E r U V ∧
      area n m * energy U V = numerator n m E r ∧
      ∀ u v, feasible n m E r u v → energy U V ≤ energy u v := by
  let l := n ⨯₃ m
  let H := area n m
  let U := ((m ⬝ᵥ E)/(r*H)) • (m - (n ⬝ᵥ m) • n) +
    (r*(l ⬝ᵥ E)/((1+r^2)*H)) • l
  let V := r • U - E
  have hn' : n ⬝ᵥ l = 0 := dot_self_cross n m
  have hm' : m ⬝ᵥ l = 0 := dot_cross_self n m
  have hH : 0 < H := hh
  have ha : m ⬝ᵥ (m - (n ⬝ᵥ m) • n) = H := by
    unfold H area
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,cross_dot_cross,hn,hm,one_mul]
  have h1 : n ⬝ᵥ U = 0 := by
    simp [U,dotProduct_add,dotProduct_smul,dotProduct_sub,hn,hn']
  have h2 : m ⬝ᵥ V = 0 := by
    unfold V U
    rw [dotProduct_sub,dotProduct_smul,dotProduct_add,dotProduct_smul,ha,dotProduct_smul,hm']
    simp only [smul_eq_mul,mul_zero,add_zero]
    field_simp
    ring
  have h3 : l ⬝ᵥ U = r*(l ⬝ᵥ E)/(1+r^2) := by
    unfold U
    simp only [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul,dotProduct_comm l m,
      dotProduct_comm l n,hn',hm',show l ⬝ᵥ l = H from rfl]
    have hp : 0 < 1+r^2 := by positivity
    field_simp
    ring
  have h4 : l ⬝ᵥ U + r*(l ⬝ᵥ V) = 0 := by
    unfold V
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,h3]
    have hp : 0 < 1+r^2 := by positivity
    field_simp
    ring
  have hf : feasible n m E r U V := ⟨h1,h2,sub_sub_cancel _ _⟩
  have he := remainder n m U V E r hn hm hr hf
  dsimp only at he
  change (n ⨯₃ m) ⬝ᵥ U + r*((n ⨯₃ m) ⬝ᵥ V) = 0 at h4
  rw [h4,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at he
  refine ⟨U,V,hf,he,fun u v hu => ?_⟩
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [he,remainder n m u v E r hn hm hr hu]
  exact le_add_of_nonneg_right (by positivity)

def rayCost (n m P Q T : V3) (d : ℝ) :=
  ∃ z w : ℝ, 0 < z ∧ 0 < w ∧ ∃ U V : V3,
    n ⬝ᵥ U = 0 ∧ m ⬝ᵥ V = 0 ∧ z • (P+U) - w • (Q+V) = T ∧ energy U V ≤ d

theorem depth_profile (n m P Q T : V3) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hh : 0 < area n m) (d : ℝ) :
    rayCost n m P Q T d ↔ ∃ r a : ℝ, 0 < r ∧ 0 < a ∧
      numerator n m (a • T - r • P + Q) r / area n m ≤ d := by
  constructor
  · rintro ⟨z,w,hz,hw,U,V,hu,hv,rfl,he⟩
    let E := (1/w) • (z • (P+U) - w • (Q+V)) - (z/w) • P + Q
    have hf : feasible n m E (z/w) U V := by
      refine ⟨hu,hv,?_⟩
      funext i
      simp only [E,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
      field_simp
      ring
    refine ⟨z/w,1/w,by positivity,by positivity,(div_le_iff₀ hh).mpr ?_⟩
    rw [mul_comm d]
    apply le_trans _ (mul_le_mul_of_nonneg_left he hh.le)
    rw [remainder n m U V E (z/w) hn hm (by positivity) hf]
    exact le_add_of_nonneg_right (by positivity)
  · rintro ⟨r,a,hr,ha,he⟩
    obtain ⟨U,V,⟨hu,hv,hf⟩,h,_⟩ := optimal n m (a • T - r • P + Q) r hn hm hr hh
    refine ⟨r/a,1/a,by positivity,by positivity,U,V,hu,hv,?_,?_⟩
    · funext i
      have e := congrFun hf i
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
      field_simp
      linarith
    · rwa [← h,mul_div_cancel_left₀ _ hh.ne'] at he
end OSG.Rays
