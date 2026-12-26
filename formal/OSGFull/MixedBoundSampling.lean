import OSGFull.MixedBoundNet
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

theorem net (Z : Set (Coord r)) (hz : IsCompact Z) (hn : Z.Nonempty)
    (L : ℝ) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (p : Fin m → Z),
        m ≤ C * (Real.sqrt ε)⁻¹ ^ r ∧ ∀ z ∈ Z, ∃ i, L * ‖(p i : Coord r) - z‖ ^ 2 ≤ ε := by
  obtain ⟨R,hr⟩ := hz.isBounded.subset_closedBall (0 : Coord r)
  have hb (z : Coord r) (h : z ∈ Z) : ‖z‖ ≤ R := by
    simpa using hr h
  have hR := (norm_nonneg _).trans (hb hn.some hn.some_mem)
  refine ⟨(2*R*Real.sqrt L+1)^r,by positivity,?_⟩
  intro ε hε hε'
  obtain ⟨h,hh,he,hcount⟩ := sampling_count r R L ε hR hl hε hε'
  obtain ⟨p,hp⟩ := grid Z R h hn hh hb
  let I := Fin r → Fin (⌊2*R/h⌋₊ + 1)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,p ∘ e.symm,hcount,?_⟩
  intro z hm
  obtain ⟨i,hi⟩ := hp z hm
  refine ⟨e i,?_⟩
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) hl.le).trans he

theorem sample {A B : Type*} (K : A → B → ℝ) (m : ℕ) (f : Fin m → A → ℝ)
    (g : Fin m → B → ℝ) (ε : ℝ) (hm : Nonempty (Fin m))
    (hlo : ∀ x y i, K x y ≤ f i x + g i y)
    (hhi : ∀ x y, ∃ i, f i x + g i y ≤ K x y + ε) :
    ∃ H : A → B → ℝ, Nonempty (CutRank.Split H (Fin m)) ∧
      ∀ x y, K x y ≤ H x y ∧ H x y ≤ K x y + ε := by
  have h : ∀ x y, ∃ i, ∀ j, f i x + g i y ≤ f j x + g j y := by
    intro x y
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => f i x + g i y) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose i hi using h
  refine ⟨fun x y => f (i x y) x + g (i x y) y,
    ⟨⟨f,g,fun j x y => hi x y j,fun x y => ⟨i x y,rfl⟩⟩⟩,?_⟩
  intro x y
  obtain ⟨j,hj⟩ := hhi x y
  exact ⟨hlo x y _,(hi x y j).trans hj⟩

end OSG.MixedBound
