import OSGFull.ManyValue
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many
def quadratic (f : ℝ → ℝ) := ∃ a b c : ℝ, ∀ t : ℝ, f t = a + t*b + t^2*c

theorem quad_add {f g : ℝ → ℝ} (hf : quadratic f) (hg : quadratic g) :
    quadratic (fun t => f t + g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  refine ⟨a+d,b+e,c+k,fun t => ?_⟩
  simp only [h,l]
  ring

theorem quad_scale (w : ℝ) {f : ℝ → ℝ} (hf : quadratic f) :
    quadratic (fun t => w * f t) := by
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨w*a,w*b,w*c,fun t => ?_⟩
  simp only [h]
  ring

variable {I R : Type} [Fintype I] [Fintype R]

theorem quad_sum (f : I → ℝ → ℝ) (h : ∀ i, quadratic (f i)) :
    quadratic (fun t => ∑ i, f i t) := by
  unfold quadratic at h
  choose a b c e using h
  refine ⟨∑ i, a i,∑ i, b i,∑ i, c i,fun t => ?_⟩
  simp only [e,sum_add_distrib,mul_sum]

theorem quad_form (M : Matrix R R ℝ) (x y : R → ℝ) :
    quadratic (fun t => (x+t • y) ⬝ᵥ M *ᵥ (x+t • y)) := by
  refine ⟨x ⬝ᵥ M *ᵥ x,x ⬝ᵥ M *ᵥ y + y ⬝ᵥ M *ᵥ x,y ⬝ᵥ M *ᵥ y,fun t => ?_⟩
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_smul,
    smul_dotProduct,smul_eq_mul]
  ring

variable [LinearOrder I] [DecidableEq R]
theorem center_form (A : Table R) (b e : R → ℝ) (w : I → ℝ) (p q : I → V3) :
    quadratic (fun t => numerator A (b+t • e) w (fun i => p i + t • q i)) := by
  unfold numerator
  apply quad_add
  · apply quad_sum
    intro i
    apply quad_scale
    have h (t : ℝ) : discrepancy A (b+t • e) (p i+t • q i) =
        discrepancy A b (p i) + t • discrepancy A e (q i) := by
      rw [discrepancy,discrepancy,discrepancy,mulVec_add,mulVec_smul,smul_sub]
      abel
    simp only [h,normal]
    exact quad_form _ _ _
  · apply quad_scale
    unfold pairs
    apply quad_sum
    intro i
    apply quad_sum
    intro j
    by_cases h : i < j
    · simp only [if_pos h]
      apply quad_scale
      have hh (t : ℝ) : p i + t • q i - (p j + t • q j) =
          (p i-p j) + t • (q i-q j) := by rw [smul_sub]; abel
      simp only [hh,tangential]
      exact quad_form _ _ _
    · simp only [if_neg h]
      exact ⟨0,0,0,by simp⟩

def shift (a : View) (v : V3) (t : ℝ) : View := { a with C := a.C + t • v }

theorem joint_center_degree (a : I → View) (j : R → I) (v : I → V3) :
    quadratic (fun t =>
      let d := fun i => shift (a i) (v i) t
      numerator (selected (axes d) j) (offsets d ∘ j) (weight ∘ d) (point ∘ d)) := by
  have hb (t : ℝ) : offsets (fun i => shift (a i) (v i) t) ∘ j =
      offsets a ∘ j + t • (fun r => axis (a (j r)) ⬝ᵥ v (j r)) := by
    funext r
    simp [offsets,shift,rhs,dotProduct_add,dotProduct_smul,add_assoc]
    rfl
  have hp (t : ℝ) : point ∘ (fun i => shift (a i) (v i) t) =
      (fun i => point (a i) + t • v i) := by
    funext i
    simp only [Function.comp_apply,point,shift,ray]
    abel
  simp only [hb,hp]
  exact center_form (selected (axes a) j) (offsets a ∘ j)
    (fun r => axis (a (j r)) ⬝ᵥ v (j r)) (weight ∘ a) (point ∘ a) v

end OSG.Many
