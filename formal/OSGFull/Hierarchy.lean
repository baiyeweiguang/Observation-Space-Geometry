import OSGFull.Mixed
noncomputable section
open Matrix OSG.Flow
namespace OSG.Assembly
variable {n : Type} [Fintype n]

inductive Schedule (N : Matrix n n ℝ) :
    {p k : Type} → [Fintype p] → [Fintype k] → [DecidableEq k] →
    Matrix n p ℝ → Matrix n k ℝ → Matrix n p ℝ → Prop where
  | single {p k : Type} [Fintype p] [Fintype k] [DecidableEq k]
      (X : Matrix n p ℝ) (Y : Matrix n k ℝ) (hp : (Yᵀ*N*Y).PosDef) :
      Schedule N X Y (lift N X Y)
  | next {p k r s : Type} [Fintype p] [Fintype k] [Fintype r] [Fintype s]
      [DecidableEq k] [DecidableEq s]
      {X : Matrix n p ℝ} {Y : Matrix n k ℝ} {L : Matrix n p ℝ}
      (prior : Schedule N X Y L) (U : Matrix p r ℝ) (V : Matrix p s ℝ)
      (hd : (Vᵀ * (Lᵀ * N * L) * V).PosDef)
      (hp : ((cols Y (X*V))ᵀ * N * cols Y (X*V)).PosDef) :
      Schedule N (X*U) (cols Y (X*V)) (L * lift (Lᵀ*N*L) U V)

variable {p k : Type} [Fintype p] [Fintype k] [DecidableEq k]
    {N : Matrix n n ℝ} {X : Matrix n p ℝ} {Y : Matrix n k ℝ} {L : Matrix n p ℝ}

theorem fold (hs : Schedule N X Y L) :
    (Yᵀ*N*Y).PosDef ∧ L = lift N X Y := by
  induction hs with
  | single _ _ hp => exact ⟨hp,rfl⟩
  | next prior U V hd hp ih =>
    obtain ⟨hy,rfl⟩ := ih
    exact ⟨hp,composition _ _ _ U V hy hd hp⟩

theorem independence (hs : Schedule N X Y L)
    (C : (n → ℝ) → (n → ℝ) → (n → ℝ) → ℝ) :
    let J := lift N X Y
    Lᵀ * N * L = Jᵀ * N * J ∧
    ∀ a b c : p → ℝ, C (L *ᵥ a) (L *ᵥ b) (L *ᵥ c) =
      C (J *ᵥ a) (J *ᵥ b) (J *ᵥ c) := by
  rw [(fold hs).2]
  exact ⟨rfl,fun _ _ _ => rfl⟩
end OSG.Assembly
