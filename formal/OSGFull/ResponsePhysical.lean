import OSGFull.ResponseBounds
import OSGFull.AxialPixelBase
import OSGFull.DimBoundTests
noncomputable section
open Set ObsGeom OSG.Axial
namespace OSG.Responses
variable {n p : ℕ}
abbrev Track (p : ℕ) := Option (Fin p) → Fin 2 → ℝ
abbrev Data (n p : ℕ) := Fin n → Track p
def measure (s : Space p) (a l : Space n) : Data n p := fun i => obs s (a i) (l i)
def per (s : Space p) (y : Track p) (t : ℝ) (X : V3) : ℝ :=
  (∑ j, ((Axial.image s t X j 0 - y j 0)^2 + (Axial.image s t X j 1 - y j 1)^2)) / (p+1)
def best (s : Space p) (y : Track p) (t : ℝ) : ℝ :=
  sInf (per s y t '' {X | visible s t X})
def score (s : Space p) (M : ℝ) (t : Space n) (y : Data n p) (i : Fin n) :=
  (∑ j, min M (best s (y j) (t i))) / n
def quality (s : Space p) (M : ℝ) (y : Track p) (t : ℝ) :=
  best s y t < M ∧ ∃ X, (∀ j, depth s t X j ∈ Ioo (7/36) (4/3)) ∧
    ∀ Y, visible s t Y → (per s y t Y = best s y t ↔ Y = X)
def good (s : Space p) (M : ℝ) (y : Data n p) :=
  ∀ i, (∃ X, visible s (1/8) X ∧ Axial.image s (1/8) X = y i) ∧
    ∀ t ∈ window, quality s M (y i) t

theorem optimal (s : Space p) {a t l M : ℝ} (hM : 0 < M) (hw : winner s a t l)
    (hm : value p (spread s) a t l < M) :
    quality s M (obs s a l) t ∧
    best s (obs s a l) t = value p (spread s) a t l / (p+1) := by
  obtain ⟨X,hX,hx,hu⟩ := hw
  have hv : visible s t X := fun j => lt_trans (by norm_num) (hX j).1
  have hd : 0 < (p:ℝ)+1 := by positivity
  have he (Y) : per s (obs s a l) t Y = raw s a t l Y / (p+1) := rfl
  have hb : best s (obs s a l) t = value p (spread s) a t l / (p+1) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨X,hv,by rw [he,hx]⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    rw [he]
    exact div_le_div_of_nonneg_right (hu _ hy).1 hd.le
  refine ⟨⟨?_,X,hX,?_⟩,hb⟩
  · rw [hb,div_lt_iff₀ hd]
    exact hm.trans_le (le_mul_of_one_le_right hM.le (by simp))
  intro Y hy
  rw [he,hb,div_left_inj' hd.ne',eq_comm,(hu Y hy).2,eq_comm]

theorem mean (s : Space p) (M : ℝ) (a l t : Space n)
    (h : ∀ i j, best s (obs s (a j) (l j)) (t i) < M ∧
      best s (obs s (a j) (l j)) (t i) = value p (spread s) (a j) (t i) (l j) / (p+1)) :
    score s M t (measure s a l) = average p (spread s) (1/((p+1)*(n:ℝ))) a t l := by
  funext i
  unfold score measure average
  simp_rw [fun j => min_eq_right (h i j).1.le,fun j => (h i j).2]
  rw [← Finset.sum_div,div_eq_mul_inv,div_eq_mul_inv,one_div,mul_inv]
  ring

end OSG.Responses
