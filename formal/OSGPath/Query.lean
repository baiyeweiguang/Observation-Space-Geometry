import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace OSG.Query
open Matrix
variable {m n : Type} [Fintype n] [Fintype m]

def score (A : Matrix n n ℝ) (b w : n → ℝ) :=
  2 * (b ⬝ᵥ w) - w ⬝ᵥ A *ᵥ w

theorem symmetry (A : Matrix n n ℝ) (h : Aᵀ = A) (u v : n → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

theorem line (A : Matrix n n ℝ) (b w p : n → ℝ) (h : Aᵀ = A) (r : ℝ) :
    score A b (w + r • p) - score A b w =
    2 * r * (p ⬝ᵥ (b - A *ᵥ w)) - r^2 * (p ⬝ᵥ A *ᵥ p) := by
  simp only [score, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [symmetry A h w p, dotProduct_comm b p]
  ring

theorem best_line (A : Matrix n n ℝ) (b w p : n → ℝ) (hp : A.PosDef)
    (hn : p ≠ 0) (r : ℝ) :
    let a := p ⬝ᵥ A *ᵥ p
    let c := p ⬝ᵥ (b - A *ᵥ w)
    let u := c/a
    score A b (w + u • p) - score A b w = c^2/a ∧
    score A b (w + r • p) ≤ score A b (w + u • p) := by
  dsimp only
  have ha : 0 < p ⬝ᵥ A *ᵥ p := by simpa using hp.dotProduct_mulVec_pos hn
  have ht : Aᵀ = A := by simpa using hp.isHermitian.eq
  have e := line A b w p ht r
  have e' := line A b w p ht ((p ⬝ᵥ (b - A *ᵥ w))/(p ⬝ᵥ A *ᵥ p))
  generalize p ⬝ᵥ (b - A *ᵥ w) = c at *
  generalize p ⬝ᵥ A *ᵥ p = a at *
  constructor
  · rw [e']
    field_simp
    ring
  · have hu : c / a * a = c := div_mul_cancel₀ c ha.ne'
    have hh := mul_nonneg ha.le (sq_nonneg (r - c/a))
    nlinarith only [e,e',hh,congrArg (fun x => r * x) hu,congrArg (fun x => c/a * x) hu]

theorem shortfall (A : Matrix n n ℝ) (b w d : n → ℝ)
    (h : Aᵀ = A) (hd : A *ᵥ d = b) :
    b ⬝ᵥ d = score A b w + (d-w) ⬝ᵥ A *ᵥ (d-w) := by
  simp only [score, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [symmetry A h d w,hd,dotProduct_comm w b,dotProduct_comm d b]
  ring

/-- The constant from the private solve survives Schur elimination.
Only the affine equations are needed. -/
theorem private_energy (B : Matrix n m ℝ) (G : Matrix m m ℝ) (c x : n → ℝ)
    (a p p₀ : m → ℝ) (hs : Gᵀ = G) (h0 : G *ᵥ p₀ = a)
    (hp : G *ᵥ p = a - Bᵀ *ᵥ x) :
    c ⬝ᵥ x + a ⬝ᵥ p = a ⬝ᵥ p₀ + (c - B *ᵥ p₀) ⬝ᵥ x := by
  have h := symmetry G hs p₀ p
  rw [hp,h0,dotProduct_sub,mulVec_transpose,dotProduct_comm p₀ (x ᵥ* B),← dotProduct_mulVec,
    dotProduct_comm p₀ a,dotProduct_comm p a,dotProduct_comm x] at h
  rw [sub_dotProduct]
  linarith

/-- One complete velocity certificate in an arbitrary transported camera chart. -/
theorem path_split (B : Matrix n m ℝ) (G : Matrix m m ℝ)
    (T S : Matrix n n ℝ) (c q w : n → ℝ) (a p p₀ : m → ℝ) (t rate : ℝ)
    (hs : Gᵀ = G) (h0 : G *ᵥ p₀ = a) (hp : G *ᵥ p = a - Bᵀ *ᵥ (T *ᵥ q))
    (hr : rate = (1-t) * (c ⬝ᵥ (T *ᵥ q) + a ⬝ᵥ p))
    (ht : Sᵀ = S) (hq : S *ᵥ q = Tᵀ *ᵥ (c - B *ᵥ p₀)) :
    rate = (1-t) * (a ⬝ᵥ p₀ + score S (Tᵀ *ᵥ (c - B *ᵥ p₀)) w +
      (q-w) ⬝ᵥ S *ᵥ (q-w)) := by
  rw [hr, private_energy B G c _ a p p₀ hs h0 hp, dotProduct_mulVec,
    ← mulVec_transpose, shortfall S _ w q ht hq, add_assoc]

/-- Off branch a velocity error and the stationarity defect both matter. -/
theorem off_branch (A : Matrix n n ℝ) (b w d g : n → ℝ) (t : ℝ)
    (h : Aᵀ = A) (hd : A *ᵥ d = b) :
    2 * ((1-t)*(b ⬝ᵥ w) - g ⬝ᵥ w) =
    (1-t) * (b ⬝ᵥ d + w ⬝ᵥ A *ᵥ w - (d-w) ⬝ᵥ A *ᵥ (d-w)) - 2*(g ⬝ᵥ w) := by
  rw [shortfall A b w d h hd,score]
  ring
end OSG.Query

