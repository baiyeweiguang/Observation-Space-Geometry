import ObsGeom.TwoRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Four rolls. On the fixed unit-depth slice, a 4 by 12 centered image array
has true cost 252, while the complex correlation relaxation has value 250.
A complex scalar is represented by its two real coordinates. -/
noncomputable section
namespace ObsGeom
open Matrix
set_option maxHeartbeats 2500000
abbrev Phase := Fin 2 → ℝ
def turn (a : Phase) : Phase := ![-a 1, a 0]
def size2 (a : Phase) := a ⬝ᵥ a

theorem phase_nonneg (a : Phase) : 0 ≤ size2 a := by
  unfold size2
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

theorem quarter_size (a : Phase) : size2 (turn a) = size2 a := by
  simp [size2,turn,dotProduct,Fin.sum_univ_succ]
  ring

theorem phase_frame (a b : Phase) :
    (a ⬝ᵥ b)^2 + (a ⬝ᵥ turn b)^2 = size2 a * size2 b := by
  simp [size2,turn,dotProduct,Fin.sum_univ_succ]
  ring

theorem phase_cauchy (a b : Phase) : (a ⬝ᵥ b)^2 ≤ size2 a * size2 b := by
  rw [← phase_frame]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem phase_single_bound (a b c : Phase) (ha : size2 a = 1)
    (hb : size2 b = 1) (hc : size2 c = 1) :
    4 * (a ⬝ᵥ b)^2 ≤ size2 ((3:ℝ) • a + (4:ℝ) • b - (5:ℝ) • c) := by
  let x := (3:ℝ) • a + (4:ℝ) • b
  let y := (5:ℝ) • c
  have hsum : size2 (x + y) + 12 * size2 (a-b) + 15 * size2 (a-c) + 20 * size2 (b-c) =
      12 * (3 * size2 a + 4 * size2 b + 5 * size2 c) := by
    simp only [size2,x,y,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  rw [ha,hb,hc] at hsum
  have hu : size2 (x+y) ≤ 144 := by
    linarith [phase_nonneg (a-b),phase_nonneg (a-c),phase_nonneg (b-c)]
  have he : (x-y) ⬝ᵥ (x+y) = 24*(a ⬝ᵥ b) := by
    unfold size2 at ha hb hc
    simp only [x,y,add_dotProduct,dotProduct_add,sub_dotProduct,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,ha,hb,hc,
      dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm c b]
    ring
  have hl := phase_cauchy (x-y) (x+y)
  rw [he] at hl
  change 4*(a ⬝ᵥ b)^2 ≤ size2 (x-y)
  linarith only [hl,mul_le_mul_of_nonneg_left hu (phase_nonneg (x-y))]

def phasePenalty (a b c d : Phase) :=
  size2 ((3:ℝ) • a + (4:ℝ) • b - (5:ℝ) • c) +
  size2 ((3:ℝ) • a + (4:ℝ) • turn b - (5:ℝ) • d)

theorem four_phase_bound (a b c d : Phase) (ha : size2 a = 1)
    (hb : size2 b = 1) (hc : size2 c = 1) (hd : size2 d = 1) :
    4 ≤ phasePenalty a b c d := by
  have h₁ := phase_single_bound a b c ha hb hc
  have h₂ := phase_single_bound a (turn b) d ha ((quarter_size b).trans hb) hd
  have h₃ := phase_frame a b
  rw [ha,hb] at h₃
  unfold phasePenalty
  linarith

/-- After double centering, the six columns displayed below occur in opposite pairs.
For unit phases this is the exact fixed-depth reprojection loss. The homogeneous
extension lets us evaluate a rank-two relaxation by summing two column costs. -/
def centeredRollCost (a b c d : Phase) :=
  164*size2 a + 136*size2 b + 50*size2 c + 50*size2 d -
  (size2 ((-4:ℝ) • a + (3:ℝ) • b) + size2 ((5:ℝ) • a + (3:ℝ) • c) +
   size2 ((5:ℝ) • b + (4:ℝ) • c) + size2 ((4:ℝ) • turn a + (3:ℝ) • b) +
   size2 ((5:ℝ) • a + (3:ℝ) • d) + size2 ((5:ℝ) • b - (4:ℝ) • turn d))/2

theorem phase_data_identity (a b c d : Phase) :
    centeredRollCost a b c d = 114*size2 a + 86*size2 b + 25*size2 c +
      25*size2 d + phasePenalty a b c d / 2 := by
  simp [centeredRollCost,phasePenalty,size2,turn,dotProduct,Fin.sum_univ_succ,vecHead,vecTail]
  ring

theorem physical_roll_cost (a b c d : Phase) (ha : size2 a = 1)
    (hb : size2 b = 1) (hc : size2 c = 1) (hd : size2 d = 1) :
    252 ≤ centeredRollCost a b c d := by
  rw [phase_data_identity,ha,hb,hc,hd]
  linarith [four_phase_bound a b c d ha hb hc hd]

theorem attained_roll_cost :
    let a : Phase := ![1,0]
    let d : Phase := ![3/5,4/5]
    size2 a = 1 ∧ size2 d = 1 ∧ centeredRollCost a a a d = 252 := by
  norm_num [centeredRollCost, size2,turn,dotProduct,Fin.sum_univ_succ]

theorem relaxed_roll_bound {ι : Type*} [Fintype ι] (a b c d : ι → Phase)
    (ha : ∑ i, size2 (a i) = 1) (hb : ∑ i, size2 (b i) = 1)
    (hc : ∑ i, size2 (c i) = 1) (hd : ∑ i, size2 (d i) = 1) :
    250 ≤ ∑ i, centeredRollCost (a i) (b i) (c i) (d i) := by
  have hpos (x y z w : Phase) : 0 ≤ phasePenalty x y z w / 2 :=
    div_nonneg (add_nonneg (phase_nonneg _) (phase_nonneg _)) (by norm_num)
  simp_rw [phase_data_identity,Finset.sum_add_distrib,← Finset.mul_sum,ha,hb,hc,hd]
  have h : 0 ≤ ∑ i, phasePenalty (a i) (b i) (c i) (d i) / 2 :=
    Finset.sum_nonneg fun i _ => hpos _ _ _ _
  linarith

theorem relaxed_roll_attained :
    let a : Phase := ![1,0]
    let b : Phase := ![0,0]
    let c : Phase := ![3/5,0]
    let d : Phase := ![4/5,0]
    let e : Phase := ![0,4/5]
    size2 a + size2 b = 1 ∧ size2 b + size2 a = 1 ∧
    size2 c + size2 d = 1 ∧ size2 c + size2 e = 1 ∧
    centeredRollCost a b c c + centeredRollCost b a d e = 250 := by
  norm_num [centeredRollCost, size2,turn,dotProduct,Fin.sum_univ_succ]
end ObsGeom
