import OSGFull.WidthPause
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n K : ℕ} {x : Knots n}

def admissible (x : Knots n) := ∀ i, 0 < x i ∧ x i < 1

theorem pause_edges (hx : admissible x) (i : Fin n) :
    pause x i 0 = 0 ∧ pause x i 2 = unit n := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hu := unit_pos hn
  have he : (n:ℝ)*unit n = 1 := by unfold unit;field_simp
  refine ⟨before i ?_,after i ?_⟩
  · unfold start
    exact add_nonneg (hx i).1.le (by positivity)
  · have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    unfold stop start
    linarith [(hx i).2,mul_le_mul_of_nonneg_right hi hu.le]

theorem pos_edges (hn : 0 < n) (hx : admissible x) : pos x 0 = 0 ∧ pos x 2 = 1 := by
  have he : (n:ℝ)*unit n = 1 := by unfold unit;field_simp
  constructor
  · simp [pos,fun i => (pause_edges hx i).1]
  · simp [pos,fun i => (pause_edges hx i).2,he];norm_num

def time (K j : ℕ) : ℝ := j*(2/(K:ℝ))
def loc (x : Knots n) (K j : ℕ) := pos x (time K j)
def mass (x : Knots n) (K j : ℕ) (i : Fin n) :=
  pause x i (time K (j+1)) - pause x i (time K j)

theorem time_mono (K : ℕ) : Monotone (time K) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem time_edges (hk : 0 < K) : time K 0 = 0 ∧ time K K = 2 := by
  simp [time];field_simp

theorem loc_edges (hn : 0 < n) (hk : 0 < K) (hx : admissible x) :
    loc x K 0 = 0 ∧ loc x K K = 1 := by
  simp only [loc,(time_edges hk).1,(time_edges hk).2]
  exact pos_edges hn hx

theorem loc_mono (h : Monotone x) (K : ℕ) : Monotone (loc x K) :=
  (pos_mono h).comp (time_mono K)

theorem mass_nonneg (x : Knots n) (K j : ℕ) (i : Fin n) : 0 ≤ mass x K j i :=
  sub_nonneg.mpr (pause_mono x i (time_mono K (Nat.le_succ _)))

theorem mass_span (x : Knots n) (K j : ℕ) :
    (∑ i, mass x K j i) + (loc x K (j+1) - loc x K j) = 2/(K:ℝ) := by
  simp only [mass,loc,pos,sum_sub_distrib,time,Nat.cast_add,Nat.cast_one]
  ring

theorem mass_support (h : Monotone x) (K j : ℕ) (i : Fin n) (hm : mass x K j i ≠ 0) :
    loc x K j ≤ x i ∧ x i ≤ loc x K (j+1) := by
  have ht := time_mono K (Nat.le_succ j)
  unfold loc
  unfold mass at hm
  constructor
  · rw [← pos_stop h i]
    apply pos_mono h
    by_contra! e
    exact hm (by rw [after i (e.le.trans ht),after i e.le,sub_self])
  · rw [← pos_start h i]
    apply pos_mono h
    by_contra! e
    exact hm (by rw [before i e.le,before i (ht.trans e.le),sub_self])

theorem mass_total (hx : admissible x) (hk : 0 < K) (i : Fin n) :
    (∑ j : Fin K, mass x K j.val i) = unit n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mass x K j i)]
  unfold mass
  rw [sum_range_sub (fun j => pause x i (time K j)),(time_edges hk).1,
    (time_edges hk).2,(pause_edges hx i).1,(pause_edges hx i).2,sub_zero]

end OSG.Width
