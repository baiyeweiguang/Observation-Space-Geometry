import Integrated.Schur
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace OSGProof
noncomputable section
open Matrix
variable {C P O : Type} [Fintype C] [Fintype P]
def line (z v : State C P) (t : ℝ) := z + t • v

omit [Fintype C] [Fintype P] in
theorem line_zero (z v : State C P) : line z v 0 = z := by simp [line]

theorem pair_add (x y v : State C P) : pair (x+y) v = pair x v + pair y v := by
  simp only [pair,Prod.fst_add, Prod.snd_add,add_dotProduct]; ring

theorem pair_scale (s : ℝ) (x v : State C P) : pair (s • x) v = s * pair x v := by
  simp only [pair,Prod.smul_fst, Prod.smul_snd, smul_dotProduct,smul_eq_mul]; ring

theorem pair_neg (x v : State C P) : pair (-x) v = -pair x v := by
  simp only [pair, Prod.fst_neg,Prod.snd_neg,neg_dotProduct];ring

/-- Smooth arithmetic before the final perspective division. -/
structure Term (C P : Type) [Fintype C] [Fintype P] where
  val : State C P → ℝ
  grad : State C P → State C P
  deriv : ∀ z v, HasDerivAt (fun t => val (line z v t)) (pair (grad z) v) 0

namespace Term
def lit (a : ℝ) : Term C P :=
  ⟨fun _ => a, fun _ => 0, by
    intro z v
    simpa [pair] using (hasDerivAt_const (0:ℝ) a)⟩

def camera [DecidableEq C] (i : C) : Term C P :=
  ⟨fun z => z.1 i, fun _ => (Pi.single i 1, 0), by
    intro z v
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (v.1 i)).const_add (z.1 i))
    simpa [pair,line,dotProduct_comm (Pi.single i (1:ℝ))] using h⟩

def point [DecidableEq P] (i : P) : Term C P :=
  ⟨fun z => z.2 i, fun _ => (0, Pi.single i 1), by
    intro z v
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (v.2 i)).const_add (z.2 i))
    simpa [pair,line,dotProduct_comm (Pi.single i (1:ℝ))] using h⟩

def plus (a b : Term C P) : Term C P :=
  ⟨fun z => a.val z+b.val z, fun z => a.grad z+b.grad z, by
    intro z v
    rw [pair_add]
    exact (a.deriv z v).add (b.deriv z v)⟩

def neg (a : Term C P) : Term C P :=
  ⟨fun z => -a.val z, fun z => -a.grad z, by
    intro z v
    rw [pair_neg]
    exact (a.deriv z v).neg⟩

def times (a b : Term C P) : Term C P :=
  ⟨fun z => a.val z*b.val z, fun z => b.val z • a.grad z + a.val z • b.grad z, by
    intro z v
    have h := (a.deriv z v).mul (b.deriv z v)
    rw [pair_add, pair_scale,pair_scale,mul_comm (b.val z)]
    simpa only [line_zero,Pi.mul_def] using h⟩

def reciprocal (a : Term C P) (h : ∀ z, a.val z ≠ 0) : Term C P :=
  ⟨fun z => (a.val z)⁻¹, fun z => (-(a.val z ^2)⁻¹) • a.grad z, by
    intro z v
    have hd := (a.deriv z v).inv (by rw [line_zero]; exact h z)
    rw [pair_scale,neg_mul, mul_comm, ← div_eq_mul_inv,← neg_div]
    simpa only [line_zero, Pi.inv_def] using hd⟩

instance : Add (Term C P) := ⟨plus⟩
instance : Sub (Term C P) := ⟨fun a b => plus a (neg b)⟩
instance : Neg (Term C P) := ⟨neg⟩
instance : Mul (Term C P) := ⟨times⟩
end Term

structure Row (C P : Type) [Fintype C] [Fintype P] where
  num : Term C P
  den : Term C P
  rho : Term C P
  obs : ℝ

namespace Row
variable (a : Row C P)
def ok (z : State C P) := 0 < a.den.val z ∧ 0 < a.rho.val z
def residual (z : State C P) := a.num.val z / a.den.val z - a.obs
def jac (z : State C P) : State C P :=
  (a.den.val z ^ 2)⁻¹ • (a.den.val z • a.num.grad z + -(a.num.val z • a.den.grad z))
theorem derivative {z : State C P} (h : a.ok z) (v : State C P) :
    HasDerivAt (fun t => a.residual (line z v t)) (pair (a.jac z) v) 0 := by
  have hd := ((a.num.deriv z v).div (a.den.deriv z v)
    (by rw [line_zero]; exact h.1.ne')).sub_const a.obs
  unfold jac
  rw [pair_scale,pair_add,pair_scale,pair_neg,pair_scale]
  rw [show (a.den.val z^2)⁻¹ * (a.den.val z * pair (a.num.grad z) v +
    -(a.num.val z * pair (a.den.grad z) v)) =
    (pair (a.num.grad z) v*a.den.val z-a.num.val z*pair (a.den.grad z) v)/a.den.val z^2 by
      rw [div_eq_mul_inv]; ring]
  simpa only [residual,Pi.div_def,line_zero] using hd
end Row

abbrev Model (C P O : Type) [Fintype C] [Fintype P] := O → Row C P
namespace Model
variable (M : Model C P O)
def visible (z : State C P) := ∀ i, (M i).ok z
def residual (z : State C P) : O → ℝ := fun i => (M i).residual z
def jac (z : State C P) : Design C P O :=
  ⟨Matrix.of (fun i => ((M i).jac z).1),Matrix.of (fun i => ((M i).jac z).2)⟩

theorem jac_correct {z : State C P} (h : M.visible z) (v : State C P) (i : O) :
    HasDerivAt (fun t => M.residual (line z v t) i) ((M.jac z).push v i) 0 :=
  (M i).derivative (h i) v

variable [Fintype O]
def cost (z : State C P) := energy (M.residual z)
def gradient (z : State C P) := (M.jac z).pull (M.residual z)
theorem gradient_correct {z : State C P} (h : M.visible z) (v : State C P) :
    HasDerivAt (fun t => M.cost (line z v t)) (2 * pair (M.gradient z) v) 0 := by
  have hd : ∀ i ∈ Finset.univ, HasDerivAt
      (fun t => M.residual (line z v t) i * M.residual (line z v t) i)
      (2 * (M.residual z i * (M.jac z).push v i)) 0 := by
    intro i _
    have hi := (M.jac_correct h v i).mul (M.jac_correct h v i)
    rw [line_zero] at hi
    rw [show 2 * (M.residual z i * (M.jac z).push v i) =
      (M.jac z).push v i * M.residual z i + M.residual z i * (M.jac z).push v i by ring]
    exact hi
  unfold gradient
  rw [← Design.duality]
  unfold cost energy dotProduct
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum hd
end Model
end
end OSGProof
