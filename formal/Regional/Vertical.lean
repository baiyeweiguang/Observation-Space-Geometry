import Regional.Core

/-! A vertical inclusion is the operation of increasing just the constant
coordinate. A matrix is abstracted by its nonnegative quadratic responses. -/
noncomputable section
namespace Regional

variable {S T Q : Type*}

def Major (f : S → ℝ) (b : ℝ) (q : S → ℝ) : Prop :=
  0 ≤ b ∧ ∀ s, f s ≤ b + q s

theorem major_shift {f g q : S → ℝ} {b e : ℝ}
    (h : Major f b q) (he : 0 ≤ e) (hb : ∀ s, g s ≤ f s + e) :
    Major g (b+e) q := by
  refine ⟨add_nonneg h.1 he,fun s => ?_⟩
  linarith only [h.2 s,hb s]

theorem major_mix {f q r : S → ℝ} {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v=1) (h : Major f a q) (g : Major f b r) :
    Major f (u*a+v*b) (fun s => u*q s+v*r s) := by
  refine ⟨add_nonneg (mul_nonneg hu h.1) (mul_nonneg hv g.1),fun s => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (h.2 s) hu,
    mul_le_mul_of_nonneg_left (g.2 s) hv,congrArg (fun z => z * f s) hs]

theorem major_add {f g q r : S → ℝ} {a b : ℝ}
    (h : Major f a q) (k : Major g b r) :
    Major (fun s => f s+g s) (a+b) (fun s => q s+r s) := by
  refine ⟨add_nonneg h.1 k.1,fun s => ?_⟩
  linarith only [h.2 s,k.2 s]

theorem major_hide {f q : S × T → ℝ} {b : ℝ}
    (h : Major f b q) (hf : NN f) (t : T) :
    Major (fun s => ⨅ u, f (s,u)) b (fun s => q (s,t)) := by
  refine ⟨h.1,fun s => ?_⟩
  have hn : NN (fun u => f (s,u)) := fun u => hf (s,u)
  exact (trial hn t).trans (h.2 (s,t))

def Family (f : S → ℝ) (q : Q → S → ℝ) := {x : ℝ × Q // Major f x.1 (q x.2)}

def response {f : S → ℝ} {q : Q → S → ℝ} (v : Q → ℝ) (x : Family f q) :=
  x.val.1 + v x.val.2

theorem response_nn {f : S → ℝ} {q : Q → S → ℝ} {v : Q → ℝ} (hv : NN v) :
    NN (fun x : Family f q => response v x) :=
  fun x => add_nonneg x.property.1 (hv x.val.2)

theorem canonical_support {f g : S → ℝ} {q : Q → S → ℝ}
    [Nonempty (Family f q)] [Nonempty (Family g q)] (v : Q → ℝ) (hv : NN v)
    {e : ℝ} (he : 0 ≤ e) (hb : ∀ s, g s ≤ f s + e) :
    (⨅ x : Family g q, response v x) ≤ (⨅ x : Family f q, response v x) + e := by
  apply compare (response_nn hv)
  intro x
  refine ⟨⟨(x.val.1+e, x.val.2),major_shift x.property he hb⟩,?_⟩
  change x.val.1 + e + v x.val.2 ≤ x.val.1 + v x.val.2 + e
  linarith

theorem canonical_exact {f : S → ℝ} {q : Q → S → ℝ}
    [Nonempty (Family f q)] (s : S) (hq : ∀ i, 0 ≤ q i s)
    (h : ∀ e : ℝ, 0 < e → ∃ b i, Major f b (q i) ∧ b + q i s ≤ f s + e) :
    (⨅ x : Family f q, response (fun i => q i s) x) = f s := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨b,i,hb,hi⟩ := h e he
    exact (trial (response_nn (f := f) (q := q) hq) ⟨(b,i),hb⟩).trans hi
  exact le_ciInf fun x => x.property.2 s

theorem compact_shift {w b t e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    (hs : w+b+t=1) :
    w/(1+e*w)+(b+e*w)/(1+e*w)+t/(1+e*w)=1 := by
  have h : 0 < 1+e*w := by positivity
  rw [← add_div, ← add_div, div_eq_iff h.ne']
  linarith

theorem compact_gap {w e : ℝ} (hw : 0 ≤ w) (hb : w ≤ 1) (he : 0 ≤ e) :
    2*e*w/(1+e*w) ≤ 2*e := by
  rw [div_le_iff₀ (by positivity : 0 < 1+e*w)]
  nlinarith only [mul_le_mul_of_nonneg_left hb he,
    mul_nonneg (sq_nonneg e) hw]

theorem compact_cut {t b q d : ℝ} (hd : 0 < d) :
    b/d + q/d < t*(1/d) ↔ b+q<t := by
  rw [← add_div, ← mul_div_assoc, mul_one,div_lt_div_iff_of_pos_right hd]

theorem zero_weight {b q t : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    ¬ b+q<t*0 := by linarith

end Regional
