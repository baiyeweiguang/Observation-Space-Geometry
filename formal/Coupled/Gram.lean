import Coupled.Core

/-! A row is one world coordinate. All matrix identities are on arbitrary
finite sets. Applying them to three rows gives the isotropic Gram costs. -/
noncomputable section
namespace Coupled
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def applyRows (A : I → J → ℝ) (x : J → ℝ) (i : I) := ∑ j, A i j*x j
def form (Q : I → I → ℝ) (x : I → ℝ) := ∑ i, x i * applyRows Q x i
def PSD (Q : I → I → ℝ) := ∀ x, 0 ≤ form Q x
def outer (w : ℝ) (v : I → ℝ) (i j : I) := w*v i*v j
def dotF (x y : I → ℝ) := ∑ i, x i*y i

omit [Fintype I] in
theorem row_add (Q S : I → J → ℝ) (x : J → ℝ) (i : I) :
    applyRows (fun i j => Q i j + S i j) x i =
    applyRows Q x i + applyRows S x i := by
  simp [applyRows,add_mul,sum_add_distrib]

theorem merge (Q S : I → I → ℝ) (x : I → ℝ) :
    form (fun i j => Q i j + S i j) x = form Q x + form S x := by
  simp only [form,row_add,mul_add,sum_add_distrib]

theorem merge_psd {Q S : I → I → ℝ} (hq : PSD Q) (hs : PSD S) :
    PSD (fun i j => Q i j+S i j) := by
  intro x
  rw [merge]
  exact add_nonneg (hq x) (hs x)

theorem outer_form (w : ℝ) (v x : I → ℝ) :
    form (outer w v) x = w*(dotF v x)^2 := by
  have he (i : I) : applyRows (outer w v) x i = w*v i*dotF v x := by
    unfold applyRows outer dotF
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  unfold form
  simp_rw [he]
  rw [sq,← mul_assoc]
  conv => rhs; lhs; rhs; unfold dotF
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem outer_psd {w : ℝ} (hw : 0 ≤ w) (v : I → ℝ) : PSD (outer w v) := by
  intro x
  rw [outer_form]
  exact mul_nonneg hw (sq_nonneg _)

def mult {K : Type*} (A : I → J → ℝ) (B : J → K → ℝ) (i : I) (k : K) :=
    ∑ j, A i j*B j k
def trn (A : I → J → ℝ) (j : J) (i : I) := A i j
def pull (Q : I → I → ℝ) (T : I → J → ℝ) := mult (trn T) (mult Q T)

omit [Fintype I] in
theorem composition {K : Type*} [Fintype K] (A : I → J → ℝ)
    (B : J → K → ℝ) (x : K → ℝ) (i : I) :
    applyRows (mult A B) x i = applyRows A (applyRows B x) i := by
  unfold applyRows mult
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem adjoint (A : I → J → ℝ) (x : J → ℝ) (y : I → ℝ) :
    dotF x (applyRows (trn A) y) = dotF (applyRows A x) y := by
  unfold dotF trn applyRows
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem specialize (Q : I → I → ℝ) (T : I → J → ℝ) (x : J → ℝ) :
    form (pull Q T) x = form Q (applyRows T x) := by
  unfold pull form
  simp_rw [composition]
  rw [show applyRows (mult Q T) x = applyRows Q (applyRows T x) from funext (composition Q T x)]
  exact adjoint T x (applyRows Q (applyRows T x))

theorem specialize_psd {Q : I → I → ℝ} (hq : PSD Q) (T : I → J → ℝ) :
    PSD (pull Q T) := by
  intro x
  rw [specialize]
  exact hq _

def reduced (Q : I → I → ℝ) (a : ℝ) (b : I → ℝ) :=
  fun i j => Q i j + outer (-1/a) b i j
def augmented (Q : I → I → ℝ) (a : ℝ) (b x : I → ℝ) (u : ℝ) :=
  form Q x+2*dotF b x*u+a*u^2

theorem schur_identity (Q : I → I → ℝ) {a : ℝ} (ha : 0 < a)
    (b x : I → ℝ) (u : ℝ) :
    augmented Q a b x u = form (reduced Q a b) x+a*(u+dotF b x/a)^2 := by
  unfold augmented reduced
  rw [merge,outer_form]
  field_simp
  ring

theorem schur_winner (Q : I → I → ℝ) {a : ℝ} (ha : 0 < a) (b x : I → ℝ) :
    augmented Q a b x (-(dotF b x/a)) = form (reduced Q a b) x := by
  rw [schur_identity Q ha]
  ring

theorem schur_le (Q : I → I → ℝ) {a : ℝ} (ha : 0 < a) (b x : I → ℝ) (u : ℝ) :
    form (reduced Q a b) x ≤ augmented Q a b x u := by
  rw [schur_identity Q ha]
  exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))

theorem schur_psd (Q : I → I → ℝ) {a : ℝ} (ha : 0 < a) (b : I → ℝ)
    (hp : ∀ x u, 0 ≤ augmented Q a b x u) :
    PSD (reduced Q a b) := by
  intro x
  rw [← schur_winner Q ha]
  apply hp

theorem zero_pivot {t v : ℝ} (h : ∀ u : ℝ, 0 ≤ t+2*v*u) : v = 0 := by
  by_contra hv
  have h' := h (-(t+1)/(2*v))
  have hh : 2*v*(-(t+1)/(2*v)) = -(t+1) := by field_simp
  linarith

end Coupled
