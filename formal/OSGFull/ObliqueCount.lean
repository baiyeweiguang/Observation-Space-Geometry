import OSGFull.ObliqueGrid
open Set
noncomputable section
namespace OSG.Oblique

abbrev Job (K : ℕ) := Bool × Bool × Fin (K+1)
def order (s : Scene) (b : Bool) := if b then flip s else s
def work (s : Scene) (D : ℝ) (K : ℕ) : Set (Job K) :=
  {j | j.2.1 = false ∨ active (order s j.1) D}
def evaluate (s : Scene) (D : ℝ) {K : ℕ} (j : Job K) :=
  let t := order s j.1
  if j.2.1 then solve (-D) D (near t) (tick K 0 (r₀ D) j.2.2.val)
  else solve 0 (2*D) (ordinary t) (tick K (r₀ D) 1 j.2.2.val)
theorem operations (s : Scene) (D : ℝ) (K : ℕ) :
    (work s D K).ncard ≤ 4*(K+1) ∧ evaluate s D '' work s D K = tests s D K := by
  constructor
  · exact (ncard_le_ncard (subset_univ _)).trans_eq
      (by simp [Job];ring)
  ext z
  constructor
  · rintro ⟨⟨u,b,i⟩,h,rfl⟩
    cases u <;> cases b <;> simp only [work,mem_setOf_eq,order,Bool.false_eq_true,if_false,
      if_true,Bool.true_eq_false,false_or,tests,samples,mem_union,evaluate] at h ⊢
    · exact Or.inl (Or.inl ⟨i,rfl⟩)
    · exact Or.inl (Or.inr ⟨h,i,rfl⟩)
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    · exact Or.inr (Or.inr ⟨h,i,rfl⟩)
  · rintro ((⟨j,rfl⟩|⟨hg,j,rfl⟩)|(⟨j,rfl⟩|⟨hg,j,rfl⟩))
    · exact ⟨(false,false,j),Or.inl rfl,rfl⟩
    · exact ⟨(false,true,j),Or.inr hg,rfl⟩
    · exact ⟨(true,false,j),Or.inl rfl,rfl⟩
    · exact ⟨(true,true,j),Or.inr hg,rfl⟩

theorem grid_solve {s : Scene} {Y σ D : ℝ} {K : ℕ}
    (h : Valid s Y σ) (hd : large Y σ D) (hK : 0 < K) :
    (work s D K).ncard ≤ 4*(K+1) ∧
    IsLeast (evaluate s D '' work s D K) (estimate s D K) ∧
    0 ≤ estimate s D K - exactCost s ∧
    estimate s D K - exactCost s ≤ Cstar Y σ D/(4*(K:ℝ)^2) := by
  obtain ⟨hw,he⟩ := operations s D K
  obtain ⟨hm,_,hcost⟩ := uniform_grid h hd hK
  rw [he]
  exact ⟨hw,hm,hcost⟩
end OSG.Oblique
