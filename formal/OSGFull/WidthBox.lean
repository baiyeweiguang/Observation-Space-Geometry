import OSGFull.WidthUpper
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {r n : ℕ} {x : Knots r}

def box (r : ℕ) := {v : Knots r | ∀ i, -1 ≤ v i ∧ v i ≤ 1}
def edge (i : Fin r) : ℝ := ((i.val:ℝ) + 1 / 4) / r
def span (r : ℕ) : ℝ := 1 / (2*r)
def move (x : Knots r) (i : Fin r) := edge i + (1+x i)*(span r/2)

theorem box_neg (h : x ∈ box r) : -x ∈ box r := by
  intro i
  simp only [Pi.neg_apply]
  constructor <;> linarith [(h i).1,(h i).2]

theorem span_pos (i : Fin r) : 0 < span r := by
  have hr := Nat.zero_lt_of_lt i.isLt
  unfold span;positivity

theorem edge_bounds (i : Fin r) : 0 < edge i ∧ edge i + span r < 1 := by
  have hr := Nat.zero_lt_of_lt i.isLt
  have hi : (i.val:ℝ)+1 ≤ r := by exact_mod_cast i.isLt
  unfold edge span
  constructor
  · positivity
  · field_simp;linarith

theorem edge_lt {i j : Fin r} (hij : i < j) : edge i + span r ≤ edge j := by
  have hr := Nat.zero_lt_of_lt i.isLt
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
  unfold edge span;field_simp;linarith

theorem move_bounds (h : x ∈ box r) (i : Fin r) :
    edge i ≤ move x i ∧ move x i ≤ edge i + span r := by
  unfold move
  have hu := span_pos i
  constructor <;> nlinarith [(h i).1,(h i).2]

abbrev Cells (n r : ℕ) := Fin r × Fin (n/r) ⊕ Fin (n%r)
def indexing (n r : ℕ) : Fin n ≃ Cells n r :=
  Fintype.equivOfCardEq (by simp [Cells,Nat.div_add_mod])

def values (n : ℕ) (x : Knots r) : Cells n r → ℝ :=
  Sum.elim (fun i => move x i.1) (fun _ => 1/2)
def family (n : ℕ) (x : Knots r) : Knots n := values n x ∘ indexing n r

theorem family_cont (n r : ℕ) : Continuous (family (r := r) n) := by
  apply continuous_pi
  intro i
  simp only [family,Function.comp_apply,values]
  cases indexing n r i
  · simp only [Sum.elim_inl,move];fun_prop
  · exact continuous_const

theorem family_legal (n : ℕ) (h : x ∈ box r) : admissible (family n x) := by
  intro i
  simp only [family,Function.comp_apply,values]
  cases indexing n r i with
  | inl j =>
    have hc := move_bounds h j.1
    have he := edge_bounds j.1
    exact ⟨he.1.trans_le hc.1,hc.2.trans_lt he.2⟩
  | inr j => norm_num

theorem profile_family (n : ℕ) (x : Knots r) (s : ℝ) :
    Hinge.profile (family n x) s =
    ((n/r : ℕ):ℝ) * (∑ i, bwH (move x i) s) + ((n%r : ℕ):ℝ)*bwH (1/2) s := by
  have he : Hinge.profile (family n x) s = ∑ i, bwH (values n x i) s :=
    Fintype.sum_equiv (indexing n r) _ _ fun _ => rfl
  rw [he,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [values,Finset.mul_sum]

theorem fraction (hr : 0 < r) (hn : r ≤ n) :
    1 / (2*(r:ℝ)) ≤ ((n/r : ℕ):ℝ)/n := by
  have hn' := hr.trans_le hn
  have ht : n ≤ 2*r*(n/r) := by
    have hm := Nat.le_mul_of_pos_right r (Nat.div_pos hn hr)
    have hv := Nat.div_add_mod n r
    have hs := Nat.mod_lt n hr
    rw [Nat.mul_assoc];omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast ht

end OSG.Width
