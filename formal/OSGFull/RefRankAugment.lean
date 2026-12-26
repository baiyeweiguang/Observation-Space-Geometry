import OSGFull.RefRankSchur
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

abbrev PairData (P : Type) := P × Fin 2 → ℝ

def rayMotion (q : V3) := lens q * motion q

def radialRow (q : V3) (r : Fin 2 → ℝ) (d : DOF) :=
  if d.1 = 0 then -(∑ j, r j * lens q j d.2) else 0

def augmentedRow (q : V3) (r : Fin 2 → ℝ) (d : DOF) : V3 :=
  ![rayMotion q 0 d,rayMotion q 1 d,radialRow q r d]

variable {P : Type}

def augmented (q : P → V3) (r : PairData P) : Matrix (P × Axis) DOF ℝ :=
  Matrix.of fun a d => augmentedRow (q a.1) (fun j => r (a.1,j)) d a.2

def posePixel (q : P → V3) : Matrix (P × Fin 2) DOF ℝ :=
  Matrix.of fun a d => rayMotion (q a.1) a.2 d

theorem augmented_first (q : P → V3) (r : PairData P) :
    posePixel q = (augmented q r).submatrix select id := by
  ext ⟨a,k⟩ d
  fin_cases k <;> rfl

theorem posePixel_surj {q : P → V3} {r : PairData P}
    (h : Surjective (augmented q r).mulVec) : Surjective (posePixel q).mulVec := by
  rw [augmented_first q r]
  apply restrict_surjective _ h
  intro a b he
  exact Prod.ext (congrArg (fun p : P × Axis => p.1) he)
    (Fin.castSucc_injective _ (congrArg (fun p : P × Axis => p.2) he))

def sample : Fin 2 → V3 := ![![0,0,1],![1,1,2]]
def bias : PairData (Fin 2) := fun p => ![![-1,0],![1,-1]] p.1 p.2

set_option maxHeartbeats 500000 in
theorem augmented_sample : Surjective (augmented sample bias).mulVec := by
  have h : Injective (augmented sample bias).mulVec := by
    intro u v he
    have h0 := congrFun he (0,0)
    have h1 := congrFun he (0,1)
    have h2 := congrFun he (0,2)
    have h3 := congrFun he (1,0)
    have h4 := congrFun he (1,1)
    have h5 := congrFun he (1,2)
    norm_num [mulVec,dotProduct,Fintype.sum_prod_type,augmented,augmentedRow,rayMotion,
      radialRow,sample,bias,lens,Matrix.mul_apply,motion,turn,numerator,Matrix.one_apply,
      Fin.sum_univ_three,Axis,Matrix.cons_val_two] at h0 h1 h2 h3 h4 h5
    funext i
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> linarith! only [h0,h1,h2,h3,h4,h5]
  rw [surjective_iff_rank,(injective_iff_rank _).mp h]

theorem rows_of_sample (e : P ↪ Fin 2) :
    Surjective (augmented (sample ∘ e) (fun a => bias (e a.1,a.2))).mulVec := by
  let f := fun p : P × Axis => (e p.1,p.2)
  have hf : Injective f := by
    intro a b he
    exact Prod.ext (e.injective (congrArg Prod.fst he))
      (congrArg (fun p : Fin 2 × Axis => p.2) he)
  have he : augmented (sample ∘ e) (fun a => bias (e a.1,a.2)) =
      (augmented sample bias).submatrix f id := rfl
  rw [he]
  exact restrict_surjective _ augmented_sample hf

theorem augmented_rat {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {q : X → P → V3} (hq : ∀ a, VecRat x (fun y => q y a))
    (hn : ∀ a, q x a 2 ≠ 0) (r : PairData P) : MatRat x (fun y => augmented (q y) r) := by
  rintro ⟨a,k⟩ d
  have hl := (hq a).lens (hn a)
  have hr := hl.mul (hq a).motion
  fin_cases k
  · exact hr 0 d
  · exact hr 1 d
  · change RatAt x (fun y => radialRow (q y a) (fun j => r (a,j)) d)
    by_cases hd : d.1 = 0
    · simp only [radialRow,if_pos hd]
      exact (RatAt.sum Finset.univ (fun j y => r (a,j) * lens (q y a) j d.2)
        (fun j => (RatAt.const x _).mul (hl _ _))).neg
    · simp only [radialRow,if_neg hd]
      exact RatAt.const _ _

end OSG.RefRank
