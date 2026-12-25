import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
/-! Depth and the four pixel slacks form the image of a linear map.
Signs here are sides of homogeneous linear constraints, never inlier labels. -/
noncomputable section
namespace ObsGeom
open Finset Matrix
variable {E I J N : Type*}

def visibleSide (C : Submodule ℝ (N → ℝ)) (i : N) : Prop :=
  ∃ w ∈ C, (∀ j, 0 ≤ w j) ∧ 0 < w i

theorem side_collect [Fintype E] (C : Submodule ℝ (N → ℝ)) (d : E → N) :
    (∀ e, visibleSide C (d e)) ↔
    ∃ w ∈ C, (∀ j, 0 ≤ w j) ∧ ∀ e, 0 < w (d e) := by
  constructor
  · intro h
    unfold visibleSide at h
    choose w hw hn hp using h
    refine ⟨∑ e, w e,C.sum_mem (fun e _ => hw e),fun j => ?_,fun e => ?_⟩
    · simp only [Finset.sum_apply]
      exact sum_nonneg (fun i _ => hn i j)
    · simp only [Finset.sum_apply]
      exact (hp e).trans_le (single_le_sum (f:=fun i => w i (d e))
        (fun i _ => hn i _) (mem_univ e))
  · rintro ⟨w,hw,hn,hp⟩ e
    exact ⟨w,hw,hn,hp e⟩

theorem dual_excludes [Fintype N] (C : Submodule ℝ (N → ℝ)) (i : N)
    (v : N → ℝ) (hn : ∀ j, 0 ≤ v j) (hp : 0 < v i)
    (ortho : ∀ w ∈ C, ∑ j, v j*w j = 0) : ¬ visibleSide C i := by
  rintro ⟨w,hw,hnw,hpw⟩
  have h := single_le_sum (f:=fun j => v j * w j)
    (fun j _ => mul_nonneg (hn j) (hnw j)) (mem_univ i)
  rw [ortho w hw] at h
  exact (mul_pos hp hpw).not_ge h

theorem price_preserves [Fintype N] (s x y : N → ℝ) (hs : ∀ i, 0 < s i) :
    ∑ i, (x i / s i) * (s i * y i) = ∑ i, x i*y i := by
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,div_mul_cancel₀ _ (hs i).ne']

def slacks (a b r t : ℝ) (p : V3) : Fin 5 → ℝ :=
  ![p 2,p 0-(a-r)*p 2,(a+r)*p 2-p 0,p 1-(b-t)*p 2,(b+t)*p 2-p 1]

theorem box_one (a r x z : ℝ) (hz : 0 < z) :
    |x/z-a| ≤ r ↔ 0 ≤ x-(a-r)*z ∧ 0 ≤ (a+r)*z-x := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hz,div_le_iff₀ hz]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem box_slacks (a b r t : ℝ) (p : V3) :
    (0 < p 2 ∧ |p 0/p 2-a| ≤ r ∧ |p 1/p 2-b| ≤ t) ↔
    (∀ j, 0 ≤ slacks a b r t p j) ∧ 0 < slacks a b r t p 0 := by
  constructor
  · rintro ⟨h,hx,hy⟩
    obtain ⟨x₁,x₂⟩ := (box_one _ _ _ _ h).mp hx
    obtain ⟨y₁,y₂⟩ := (box_one _ _ _ _ h).mp hy
    refine ⟨?_,h⟩
    intro j; fin_cases j
    · exact h.le
    · exact x₁
    · exact x₂
    · exact y₁
    · exact y₂
  · rintro ⟨h,hp⟩
    have hz : 0 < p 2 := hp
    exact ⟨hz,(box_one _ _ _ _ hz).mpr ⟨h 1,h 2⟩,(box_one _ _ _ _ hz).mpr ⟨h 3,h 4⟩⟩

def slackMap (c : E → I) (p : E → J) (R : I → M3) (a b r t : E → ℝ) :
    ((I → V3) × (J → V3)) →ₗ[ℝ] ((E × Fin 5) → ℝ) where
  toFun x i := slacks (a i.1) (b i.1) (r i.1) (t i.1)
    (R (c i.1) *ᵥ (x.2 (p i.1) - x.1 (c i.1))) i.2
  map_add' x y := by
    funext ⟨e,k⟩
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_sub_add_comm,mulVec_add]
    fin_cases k <;> dsimp [slacks] <;> ring
  map_smul' s x := by
    funext ⟨e,k⟩
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← smul_sub,mulVec_smul,
      RingHom.id_apply,smul_eq_mul]
    fin_cases k <;> dsimp [slacks] <;> ring

theorem box_side_iff [Fintype E] (c : E → I) (p : E → J) (R : I → M3) (a b r t : E → ℝ) :
    (∀ e, visibleSide (LinearMap.range (slackMap c p R a b r t)) (e,0)) ↔
    ∃ C : I → V3, ∃ X : J → V3, ∀ e,
      let w := R (c e) *ᵥ (X (p e)-C (c e))
      0 < w 2 ∧ |w 0/w 2-a e| ≤ r e ∧ |w 1/w 2-b e| ≤ t e := by
  rw [side_collect]
  constructor
  · rintro ⟨_,⟨⟨C,X⟩,rfl⟩,hn,hp⟩
    exact ⟨C,X,fun e => (box_slacks _ _ _ _ _).mpr ⟨fun j => hn (e,j),hp e⟩⟩
  · rintro ⟨C,X,h⟩
    have he (e) := (box_slacks _ _ _ _ _).mp (h e)
    exact ⟨_,⟨(C,X),rfl⟩,fun i => (he i.1).1 i.2,fun e => (he e).2⟩
end ObsGeom
