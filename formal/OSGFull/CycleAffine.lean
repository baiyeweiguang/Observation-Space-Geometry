import OSGFull.CycleMatrix
open Matrix ObsGeom
noncomputable section
namespace OSG.Cycle

variable {I J E R : Type}

abbrev Pixels (E : Type) := E ⊕ E → ℝ

structure Slice (I E : Type) where
  U : I → M3
  z : E → ℝ
  proper : ∀ i, Proper (U i)
  positive : ∀ e, 0 < z e

variable (camera : E → I) (point : E → J) (B : Matrix R E ℝ) (s : Slice I E)

def ray (u : Pixels E) (e : E) : V3 :=
  s.z e • (s.U (camera e) *ᵥ ![u (.inl e), u (.inr e), 1])

def rows : Matrix (R × Fin 3) (E ⊕ E) ℝ := Matrix.of fun a =>
  Sum.elim (fun e => B a.1 e * s.z e * s.U (camera e) a.2 0)
    (fun e => B a.1 e * s.z e * s.U (camera e) a.2 1)

variable [Fintype E]

def rhs (a : R × Fin 3) : ℝ := -(∑ e, B a.1 e * s.z e * s.U (camera e) a.2 2)

theorem residual (u : Pixels E) (a : R) (k : Fin 3) :
    (rows camera B s *ᵥ u) (a,k) - rhs camera B s (a,k) =
      (B *ᵥ (fun e => ray camera s u e k)) a := by
  simp [rows,rhs,ray,mulVec,dotProduct,Fintype.sum_sum_type,sub_neg_eq_add,
    Fin.sum_univ_three,mul_add,Finset.sum_add_distrib,mul_assoc]

variable [Fintype R]

theorem equations (h : CycleBasis camera point B) (u : Pixels E) :
    rows camera B s *ᵥ u = rhs camera B s ↔
    ∃ C : I → V3, ∃ X : J → V3, ∀ e,
      X (point e) - C (camera e) = ray camera s u e := by
  rw [← integrate camera point B h]
  constructor
  · intro he k
    funext a
    rw [← residual,he,sub_self]
    rfl
  · intro he
    funext a
    apply sub_eq_zero.mp
    rw [residual,he]
    rfl

/-- A fixed slice of the original pinhole model, using camera-to-world U. -/
def realizes (u : Pixels E) : Prop :=
  ∃ C : I → V3, ∃ X : J → V3, ∀ e,
    let p := (s.U (camera e))ᵀ *ᵥ (X (point e) - C (camera e))
    p 2 = s.z e ∧ p 0 / p 2 = u (.inl e) ∧ p 1 / p 2 = u (.inr e)

theorem physical (h : CycleBasis camera point B) (u : Pixels E) :
    rows camera B s *ᵥ u = rhs camera B s ↔ realizes camera point s u := by
  rw [equations camera point B s h]
  constructor
  · rintro ⟨C,X,hx⟩
    refine ⟨C,X,fun e => ?_⟩
    dsimp only
    rw [hx,ray,mulVec_smul,mulVec_mulVec,(s.proper _).1,one_mulVec,← ray_scaled]
    exact ⟨rfl,(ray_iff _ _ _ (s.positive e)).mpr rfl⟩
  · rintro ⟨C,X,hx⟩
    refine ⟨C,X,fun e => ?_⟩
    have h' := hx e
    dsimp only at h'
    have hz := h'.1.symm ▸ s.positive e
    have he := (ray_iff _ _ _ hz).mp h'.2
    rw [h'.1,ray_scaled] at he
    rw [ray,← mulVec_smul,← he,mulVec_mulVec,Matrix.mul_eq_one_comm.mp (s.proper _).1,one_mulVec]

omit [Fintype E] in
theorem physical_union (u : Pixels E) :
    calibratedImage camera point (fun e => u (.inl e)) (fun e => u (.inr e)) ↔
    ∃ t : Slice I E, realizes camera point t u := by
  constructor
  · rintro ⟨U,hU,C,X,hx⟩
    let z := fun e => (U (camera e) *ᵥ (X (point e) - C (camera e))) 2
    refine ⟨⟨fun i => (U i)ᵀ,z,fun i => proper_transpose (hU i),fun e => (hx e).1⟩,C,X,fun e => ?_⟩
    dsimp only
    rw [transpose_transpose]
    exact ⟨rfl,(hx e).2⟩
  · rintro ⟨t,C,X,hx⟩
    refine ⟨fun i => (t.U i)ᵀ,fun i => proper_transpose (t.proper i),C,X,fun e => ?_⟩
    exact ⟨(hx e).1.symm ▸ t.positive e,(hx e).2⟩

end OSG.Cycle
