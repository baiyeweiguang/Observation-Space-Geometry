import OSGFull.AntipodeMesh
open Metric
noncomputable section
namespace OSG.Antipode
variable {n d : ℕ}

def refineOp (n : ℕ) : ℕ → Co (Point n) → Co (Point n)
  | 0 => sub corner
  | k+1 => refineOp n k ∘ sub mid

theorem refine_natural (n k : ℕ) : Natural (refineOp n k) := by
  induction k with
  | zero => exact Natural.subdivision _ corner_neg
  | succ k ih => exact ih.comp (Natural.subdivision _ mid_neg)

theorem refine_support {l t : List (Point n)} (h : Signed t l) (hl : l.Sublist (axes n))
    (k : ℕ) (f : Co (Point n)) (hv : refineOp n k f t ≠ 0) :
    ∃ m, m.length = l.length ∧ fixed m ∧ mesh m (2*(1/2:ℝ)^k) ∧ f m ≠ 0 := by
  induction k generalizing f with
  | zero =>
    obtain ⟨m,hm,he⟩ := sub_support corner f t hv
    have hf := corner_fixed h hl hm
    exact ⟨m,hm.length.trans (List.Forall₂.length_eq h),hf,by simpa using coarse hf,he⟩
  | succ k ih =>
    obtain ⟨m,hm,hf,he,ha⟩ := ih (sub mid f) hv
    obtain ⟨u,hu,hv⟩ := sub_support _ _ _ ha
    refine ⟨u,hu.length.trans hm,mid_fixed hu hf,?_,hv⟩
    rw [pow_succ,← mul_assoc,mul_one_div]
    exact halves hu he (by positivity)

theorem on_sphere {l : List (Point n)} (h : fixed l) (x) (hx : x ∈ l) :
    x ∈ sphere (0:Point n) 1 := by
  rw [mem_sphere,dist_zero_right]
  obtain ⟨i,b,hb,he⟩ := h.2 (List.ne_nil_of_mem hx)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)) ?_
  · rw [Real.norm_eq_abs];exact h.1 _ hx _
  · have hi := norm_le_pi_norm x i
    rwa [Real.norm_eq_abs,he x hx,hb] at hi

theorem close {l : List (Point n)} {r : ℝ} (hm : mesh l r) (hr : 0 ≤ r)
    (x) (hx : x ∈ l) (y) (hy : y ∈ l) : dist x y ≤ r :=
  (dist_pi_le_iff hr).mpr (fun i => by rw [Real.dist_eq];exact hm x hx y hy i)

/-- Tucker obstruction on the boundary of the unit cube, at every mesh size. -/
theorem tucker (a : Point (d+1) → Color d)
    (ho : ∀ x ∈ sphere 0 1, a (-x) = opp (a x)) {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ sphere 0 1, ∃ y ∈ sphere 0 1, dist x y < ε ∧
      (a x).1 = (a y).1 ∧ a x ≠ a y := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (1/2:ℝ)<1 by norm_num)
  have hh : 2*(1/2:ℝ)^k < ε := by linarith
  by_contra! hn
  refine obstruction (refine_natural (d+1) k) a (axes (d+1))
    (by rw [axes_len];omega) ?_
  intro l hl t ht f hf
  obtain ⟨m,hm,h₁,h₂,h₃⟩ := refine_support ht hl k f hf
  refine ⟨m,hm,⟨?_,fun x hx => ho x (on_sphere h₁ _ hx)⟩,h₃⟩
  intro b hb c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  exact hn x (on_sphere h₁ _ hx) y (on_sphere h₁ _ hy)
    ((close h₂ (by positivity) _ hx _ hy).trans_lt hh)

end OSG.Antipode
