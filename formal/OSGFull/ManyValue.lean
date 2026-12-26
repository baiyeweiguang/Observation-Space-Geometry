import OSGFull.ManyProjection
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]

theorem optimal (A : Table R) (b : R → ℝ) (w : I → ℝ) (p : I → V3)
    (hw : 0 < W w) (y : V3) (hy : A *ᵥ y = b) (h : 0 < D A) :
    let x := solve A b (mean w p)
    energy w p y = energy w p x + W w * norm2 (y-x) ∧
    energy w p x ≤ energy w p y ∧ (energy w p x = energy w p y ↔ y=x) := by
  intro x
  have hz : A *ᵥ (y-x) = 0 := by rw [mulVec_sub,hy,solves _ _ _ h,sub_self]
  have ho : (x-mean w p) ⬝ᵥ (y-x) = 0 := by
    unfold x solve
    rw [add_sub_cancel_left]
    exact orthogonal _ _ _ hz
  have he := exact_gap _ _ x y hw.ne' ho
  refine ⟨he,(le_trans ?_ he.ge),?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hw.le (norm_zero _).1)
  · rw [he,eq_comm,add_eq_left,mul_eq_zero,or_iff_right hw.ne',(norm_zero _).2,sub_eq_zero]

variable [LinearOrder I]
def tangential (A : Table R) (x : V3) := x ⬝ᵥ L A *ᵥ x
def normal (A : Table R) (e : R → ℝ) := e ⬝ᵥ (G A).adjugate *ᵥ e
def numerator (A : Table R) (b : R → ℝ) (w : I → ℝ) (p : I → V3) :=
    (∑ i, w i * normal A (discrepancy A b (p i))) +
    (W w)⁻¹ * pairs (fun i j => w i*w j*tangential A (p i-p j))

theorem value (A : Table R) (b : R → ℝ) (w : I → ℝ) (p : I → V3)
    (hw : 0 < W w) (h : 0 < D A) :
    D A * energy w p (solve A b (mean w p)) = numerator A b w p := by
  let t := fun i => tangent A *ᵥ (mean w p - p i)
  have ht : ∑ i, w i • t i = 0 := by
    simp only [t,← mulVec_smul,← mulVec_sum,mean_sum _ _ hw.ne',mulVec_zero]
  have hp (i j : I) : tangential A (p i-p j) = D A * norm2 (t i-t j) := by
    have hh : t i-t j = -(tangent A *ᵥ (p i-p j)) := by
      simp only [t,mulVec_sub];abel
    rw [hh,tangential,← tangent_term _ _ h]
    simp [norm2]
  have he : pairs (fun i j => w i*w j*tangential A (p i-p j)) =
      D A * (W w * ∑ i, w i * norm2 (t i)) := by
    rw [← variance w t ht,pairs,pairs,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hp]
    split <;> ring
  rw [numerator,he,show (W w)⁻¹*(D A * (W w * ∑ i, w i*norm2 (t i))) =
      D A * ∑ i, w i * norm2 (t i) by rw [mul_left_comm,inv_mul_cancel_left₀ hw.ne']]
  rw [energy,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change D A * (w i * norm2 _) = _
  rw [mul_left_comm, separate _ _ _ _ h,normal]
  unfold t
  ring

def test (a : I → View) :=
  (Minors.append (axes a) (offsets a)).rank = (axes a).rank

omit [LinearOrder I] [Fintype I] in
theorem criterion (a : I → View) : test a ↔ ∃ x, physical a x := by
  simp only [test,rank_test,realizing]

theorem conditional [Nonempty I] (a : I → View) (j : R → I)
    (hj : basis (axes a) j) :
    let A := selected (axes a) j
    let h := offsets a ∘ j
    let w := weight ∘ a
    let p := point ∘ a
    let x := solve A h (mean w p)
    0 < D A ∧ (¬test a → ∀ y, ¬physical a y) ∧
    (test a → physical a x ∧ D A * total a x = numerator A h w p ∧
      ∀ y, physical a y →
        total a y = total a x + W w * norm2 (y-x) ∧ total a x ≤ total a y ∧
        (total a x = total a y ↔ y=x)) := by
  intro A h w p x
  have hw : 0 < W w := positive a
  have hg : 0 < D A := gram_pos A (hj.2.1.trans hj.2.2)
  refine ⟨hg,fun ht y hy => ht ((criterion a).mpr ⟨y,hy⟩),fun ht => ?_⟩
  have hs (y : V3) : physical a y ↔ A *ᵥ y = h :=
    (realizing _ _).trans (recover _ _ _ hj ht y)
  have hx : physical a x := (hs x).mpr (solves _ _ _ hg)
  refine ⟨hx,?_,fun y hy => ?_⟩
  · rw [cost_eq _ _ hx]
    exact value _ _ _ _ hw hg
  · rw [cost_eq _ _ hx,cost_eq _ _ hy]
    exact optimal _ _ _ _ hw _ ((hs y).mp hy) hg
end OSG.Many
