import CutRank.Rank
namespace CutRank
noncomputable section
def tight (p q : ℝ) := (p+q)^2/8
def switchVal (p q x y : ℝ) := -|x-y|-x^2-y^2-p*x-q*y

theorem switch_identity (x y p q : ℝ) :
    tight p q - switchVal p q x y =
      (x+y+(p+q)/2)^2/2 + (x-y)^2/2 + |x-y|+(p-q)*(x-y)/2 := by
  unfold tight switchVal
  ring

theorem tight_upper (p q x y : ℝ) (h : |p-q|≤2) :
    switchVal p q x y ≤ tight p q := by
  rw [← sub_nonneg,switch_identity]
  have he := mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))
  rw [←abs_mul] at he
  nlinarith [sq_nonneg (x-y),sq_nonneg (x+y+(p+q)/2),neg_le_abs ((p-q)*(x-y))]

theorem tight_hit (p q : ℝ) :
    switchVal p q (-(p+q)/4) (-(p+q)/4) = tight p q := by
  unfold switchVal tight
  rw [sub_self,abs_zero]
  ring

theorem two_branch_offset (p q z x y : ℝ) :
    ((p-z)^2+(q+z)^2)/4-(z*(x-y)-x^2-y^2-p*x-q*y) =
      (x+(p-z)/2)^2+(y+(q+z)/2)^2 := by ring

theorem strict_gap : tight 0 0 < min (((0-1:ℝ)^2+(0+1)^2)/4)
      (((0+1)^2+(0-1)^2)/4) := by norm_num [tight]

theorem tight_dist (p q : ℝ) :
    tight p (-q)+tight q (-p)-tight p (-p)-tight q (-q)=(p-q)^2/4 := by
  unfold tight
  ring

theorem tightened_rank [Fintype I] [Fintype Z] (p : I → ℝ) (e : ℝ)
    (h : ∀ i j, i ≠ j → 16*e<(p i-p j)^2) (f : I → I → ℝ)
    (ha : ∀ i j,|f i j-tight (p i) (-p j)|≤e) (s : Split f Z) :
    Fintype.card I ≤ Fintype.card Z := by
  apply swap_rank (f:=fun i j => tight (p i) (-p j)) s ha id id
  intro i j hij
  simp only [id_eq]
  linarith [h i j hij,tight_dist (p i) (p j)]

theorem switch_decoder (x y : ℝ) : min (x-y) (-(x-y)) = -|x-y| := by
  rw [abs_eq_max_neg,max_def,min_def]
  split_ifs <;> linarith

end
end CutRank
