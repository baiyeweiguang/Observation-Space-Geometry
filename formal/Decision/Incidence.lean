import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Decision.Choice
import Mathlib.Data.Fintype.Prod
namespace Decision
noncomputable section
open Finset

variable {I J K : Type*} 

def pair [Fintype I] (v u : I → ℝ) := ∑ i,v i*u i

theorem recombine [Fintype I] [Fintype J] (v : J → I → ℝ) (u : I → ℝ) (a : J → ℝ) :
    pair (fun i => ∑ j,a j*v j i) u = ∑ j,a j*pair (v j) u := by
  unfold pair
  simp_rw [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem basis_zero [Fintype I] [Fintype J] (v : J → I → ℝ) (u w : I → ℝ) (a : J → ℝ)
    (rep : ∀ i,w i=∑ j,a j*v j i) (h : ∀ j,pair (v j) u=0) : pair w u=0 := by
  rw [funext rep,recombine]
  simp [h]

theorem union_zero (f g : I → ℝ) (x : I) (ha : 0≤f x) (hb : 0≤g x) :
    f x+g x=0 ↔ f x=0 ∧ g x=0 := by
  constructor
  · intro h; constructor <;> linarith
  · intro h; linarith

theorem degree_count : Fintype.card (Fin 3 × Fin 3 × Fin 3)=27 := by
  simp

theorem two_row_cancellation (a b c d e f u v : ℝ) :
    (a-u*e)*(d-v*f)-(b-u*f)*(c-v*e)
      = a*d-b*c+u*(f*c-e*d)+v*(b*e-a*f) := by ring

theorem anchor_unique (a b x y : ℝ) (ha : a≠0) (hx : a*x=b) (hy : a*y=b) :
    x=y := mul_left_cancel₀ ha (hx.trans hy.symm)

theorem shared_anchor (a : K → Prop) (x : K) (ha : ∀ y, a y → y=x)
    (obs : J → K → Prop) (h : ∀ j,∃ y, a y ∧ obs j y) :
    ∀ j,obs j x := by
  intro j
  obtain ⟨y,hy,hj⟩ := h j
  rw [← ha y hy]
  exact hj

theorem project_join (A : I → J → Prop) (B : I → K → Prop) (x : I) :
    (∃ y z,A x y ∧ B x z) ↔ (∃ y,A x y) ∧ ∃ z,B x z := by
  constructor
  · rintro ⟨y,z,ha,hb⟩
    exact ⟨⟨y,ha⟩,z,hb⟩
  · rintro ⟨⟨y,ha⟩,z,hb⟩
    exact ⟨y,z,ha,hb⟩


theorem rank_deficit {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] W) {m : ℕ}
    (centers : Fin m → LinearMap.ker A) (hc : LinearIndependent ℝ centers) :
    Module.finrank ℝ (LinearMap.range A) + m ≤ Module.finrank ℝ V := by
  have h : m ≤ Module.finrank ℝ (LinearMap.ker A) := by
    simpa using hc.fintype_card_le_finrank
  exact (Nat.add_le_add_left h _).trans (LinearMap.finrank_range_add_finrank_ker A).le

theorem cubic_rank {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] W) (d : Module.finrank ℝ V=20)
    (c : Fin 3 → LinearMap.ker A) (hc : LinearIndependent ℝ c) :
    Module.finrank ℝ (LinearMap.range A) ≤ 17 := by
  have h := rank_deficit A c hc
  omega

end
end Decision
