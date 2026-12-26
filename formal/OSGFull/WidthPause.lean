import OSGFull.WidthSort
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n : ℕ} {x : Knots n}

theorem pos_mono (h : Monotone x) : Monotone (pos x) := by
  intro s t hst
  let gap := fun a => step a t - step a s
  let u := fun j : ℕ => if hj : j < n then gap (start x ⟨j,hj⟩) else 0
  have hd (i : Fin n) : pause x i t - pause x i s ≤ u i.val - u (i.val+1) := by
    have h₁ : u i.val = gap (start x i) := dif_pos i.isLt
    have h₂ : u (i.val+1) ≤ gap (stop x i) := by
      unfold u
      split
      · rename_i hi
        exact step_antitone hst (ordered h (show i < (⟨i.val+1,hi⟩ : Fin n) from Nat.lt_succ_self _))
      · exact (step_bounds hst _).1
    rw [h₁]
    unfold pause
    unfold gap at h₂ ⊢
    linarith
  have he : u 0 ≤ t-s := by
    unfold u
    split
    · exact (step_bounds hst _).2
    · linarith
  have h₀ : u n = 0 := dif_neg (lt_irrefl _)
  have ha := sum_le_sum (s := univ) fun i _ => hd i
  rw [Fin.sum_univ_eq_sum_range (fun j => u j - u (j+1)),sum_range_sub',h₀,
    sum_sub_distrib] at ha
  unfold pos
  linarith

theorem before (i : Fin n) {t : ℝ} (ht : t ≤ start x i) : pause x i t = 0 := by
  have hu := unit_pos (Nat.zero_lt_of_lt i.isLt)
  unfold pause step stop
  rw [max_eq_right (by linarith : t-start x i ≤ 0),
    max_eq_right (by linarith : t-(start x i+unit n) ≤ 0),sub_self]

theorem after (i : Fin n) {t : ℝ} (ht : stop x i ≤ t) : pause x i t = unit n := by
  have hu := unit_pos (Nat.zero_lt_of_lt i.isLt)
  unfold pause step
  rw [max_eq_left (show 0 ≤ t-start x i by unfold stop at ht;linarith),
    max_eq_left (sub_nonneg.mpr ht)]
  unfold stop;ring

theorem pos_start (h : Monotone x) (i : Fin n) : pos x (start x i) = x i := by
  have hp (j : Fin n) : pause x j (start x i) = if j < i then unit n else 0 := by
    split
    · rename_i hji;exact after j (ordered h hji)
    · rename_i hji
      apply before
      rcases (le_of_not_gt hji).eq_or_lt with e|e
      · rw [e]
      · exact (le_add_of_nonneg_right (unit_pos (Nat.zero_lt_of_lt i.isLt)).le).trans (ordered h e)
  have hf : (univ.filter (fun j => j < i)) = Finset.Iio i := by ext;simp
  simp only [pos,hp,sum_ite,hf,sum_const,Fin.card_Iio,nsmul_eq_mul]
  unfold start; ring

theorem pos_stop (h : Monotone x) (i : Fin n) : pos x (stop x i) = x i := by
  have hs : start x i ≤ stop x i :=
    le_add_of_nonneg_right (unit_pos (Nat.zero_lt_of_lt i.isLt)).le
  have hh := pos_mono h hs
  have he := Finset.single_le_sum (f := fun j => pause x j (stop x i) - pause x j (start x i))
    (fun j _ => sub_nonneg.mpr (pause_mono x j hs)) (mem_univ i)
  dsimp only at he
  rw [after i le_rfl,before i le_rfl,sum_sub_distrib] at he
  have hv := pos_start h i
  unfold pos at hv hh ⊢
  unfold stop at he hh ⊢
  linarith

end OSG.Width
