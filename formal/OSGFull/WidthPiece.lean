import OSGFull.WidthSort
open ObsGeom Finset
noncomputable section
namespace OSG.Width

def decode (l r m b c s : ℝ) :=
  let q := m*s^2 - 2*s*b + c
  if s ≤ l then 0 else if r ≤ s then q else (s-l)/(r-l) * q

variable {n : ℕ}
theorem one_piece (p x : Knots n) (l r s : ℝ) (hlr : l ≤ r)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, p i ≠ 0 → l ≤ x i ∧ x i ≤ r) :
    let m := ∑ i, p i
    let z := bwCost univ p x s -
      decode l r m (∑ i, p i*x i) (∑ i, p i*(x i)^2) s
    (z ≠ 0 → l < s ∧ s < r) ∧ |z| ≤ m * (r-l)^2 := by
  let y := fun i => if p i = 0 then l else x i
  have hy (i : Fin n) (_ : i ∈ univ) : l ≤ y i ∧ y i ≤ r := by
    unfold y
    split
    · exact ⟨le_rfl,hlr⟩
    · rename_i h; exact hx i h
  have eq : bwCost univ p x s = bwCost univ p y s := by
    apply sum_congr rfl;intro i _
    by_cases h : p i=0 <;> simp [h,y]
  have eq' : bwQ univ p x s = bwQ univ p y s := by
    rw [bw_moments,bw_moments]
    apply sum_congr rfl;intro i _
    by_cases h : p i=0 <;> simp [h,y]
  have h0 : 0 ≤ (∑ i, p i) * (r-l)^2 :=
    mul_nonneg (sum_nonneg fun i _ => hp i) (sq_nonneg _)
  dsimp only [decode]
  change ((bwCost univ p x s - (if s ≤ l then 0 else if r ≤ s then bwQ univ p x s
    else (s-l)/(r-l)*bwQ univ p x s)) ≠ 0 → _) ∧ _
  rw [eq]
  by_cases h : s ≤ l
  · simp only [if_pos h,bw_left univ p y s (fun i hi => h.trans (hy i hi).1)]
    simp [h0]
  have hs := lt_of_not_ge h
  by_cases h' : r ≤ s
  · have e := (bw_right univ p y s (fun i hi => (hy i hi).2.trans h')).trans eq'.symm
    simp only [if_neg h,if_pos h',e]
    simp [bwQ,h0]
  have hr := lt_of_not_ge h'
  have hl := sub_pos.mpr (hs.trans hr)
  simp only [if_neg h,if_neg h']
  refine ⟨fun _ => ⟨hs,hr⟩,?_⟩
  have e := bw_mixed univ p y hy (fun i _ => hp i) hs.le hr.le
    (div_nonneg (sub_nonneg.mpr hs.le) hl.le)
    ((div_le_one hl).mpr (sub_le_sub_right hr.le l))
  rw [← eq'] at e
  exact e
end OSG.Width
