import OSGFull.WindowNorm
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {k : ℕ}

theorem prefix_bound (d : Views k) (a : Steps k) (h0 : d 0 = 0)
    (h : ∀ i : Fin k, d i.succ - d i.castSucc = a i) :
    size d ≤ (k:ℝ) * size a := by
  have H (j : Fin (k+1)) : len (d j) ≤ ∑ i : Fin k, if i.val < j.val then len (a i) else 0 := by
    induction j using Fin.induction with
    | zero => simp [h0,len]
    | succ j ih =>
      have he (i : Fin k) : (if i.val < j.succ.val then len (a i) else 0) =
          (if i.val < j.castSucc.val then len (a i) else 0) +
          (if j = i then len (a i) else 0) := by
        by_cases hji : j = i
        · subst i; simp
        have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
        simp [hji,show i.val < j.val + 1 ↔ i.val < j.val by omega]
      have hd : d j.succ = d j.castSucc + a j := by rw [← h];abel
      rw [hd]
      simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
      exact (tri _ _).trans (add_le_add_left ih _)
  have H' (j) : len (d j) ≤ ∑ i, len (a i) := by
    apply (H j).trans
    exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact nn _
  have hh : (∑ i, len (a i))^2 ≤ (k:ℝ)*size a^2 := by
    have hu : ∑ i, len (a i) ≤ Real.sqrt (k:ℝ)*size a := by
      simpa [size] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin k => (1:ℝ)) (fun i => len (a i))
    have hk := pow_le_pow_left₀ (sum_nonneg (fun _ _ => nn _)) hu 2
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at hk
  apply mono (mul_nonneg (by positivity) (ss _))
  rw [stacked,Fin.sum_univ_succ (fun j => len (d j)^2)]
  have hz : len (d 0) = 0 := by simp [len,h0]
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply (sum_le_sum fun i _ => (pow_le_pow_left₀ (nn _) (H' i.succ) 2).trans hh).trans
  simp [sq];ring_nf
  exact le_rfl

def loss (k : ℕ) (θ : ℝ) := (k:ℝ)*θ/(1-(k:ℝ)*θ)
theorem error (x z : Views k) (ω : Steps k) (θ : ℝ) (ht : 0 ≤ θ)
    (hk : (k:ℝ)*θ < 1) (ha : ∀ i, len (ω i) ≤ θ) (h0 : x 0 = z 0)
    (he : ∀ i : Fin k, (x-z) i.succ - (x-z) i.castSucc = ω i ⨯₃ av x i) :
    size (x-z) ≤ loss k θ * size z := by
  let a := fun i => ω i ⨯₃ av x i
  have hb : size a ≤ θ * size (av x) := by
    apply mono (mul_nonneg ht (ss _))
    rw [mul_pow,stacked,stacked,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (nn _) ((cross_bound _ _).trans
      (mul_le_mul_of_nonneg_right (ha i) (nn _))) 2
  have hc : size (av x) ≤ size z + size (x-z) :=
    (average x).trans (by simpa only [add_sub_cancel] using triangle z (x-z))
  apply OSGWindows.chord _ _ _ hk
  rw [mul_assoc]
  exact (prefix_bound _ a (by simp [h0]) he).trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hc ht)) (by positivity))
end OSG.Window
