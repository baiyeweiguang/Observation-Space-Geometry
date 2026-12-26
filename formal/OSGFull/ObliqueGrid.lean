import OSGFull.ObliqueQuadratic
import OSGFull.ObliqueMesh
open Set
noncomputable section
namespace OSG.Oblique

def solve (l u : ℝ) (f : ℝ × ℝ → ℝ) (r : ℝ) :=
  f (r,optimum l u (fun t => f (r,t)))
def samples (s : Scene) (D : ℝ) (K : ℕ) :=
  grid K (r₀ D) 1 (solve 0 (2*D) (ordinary s)) ∪
    {z | active s D ∧ z ∈ grid K 0 (r₀ D) (solve (-D) D (near s))}
def tests (s : Scene) (D : ℝ) (K : ℕ) := samples s D K ∪ samples (flip s) D K
def estimate (s : Scene) (D : ℝ) (K : ℕ) := sInf (tests s D K)
def exactCost (s : Scene) := sInf (values s)

variable {K : ℕ} {Y σ D : ℝ} {s : Scene}

theorem size_bound (s : Scene) (D : ℝ) (K : ℕ) : (samples s D K).Finite ∧
    (samples s D K).Nonempty ∧ (samples s D K).ncard ≤ 2*(K+1) := by
  let g := grid K (r₀ D) 1 (solve 0 (2*D) (ordinary s))
  let q := grid K 0 (r₀ D) (solve (-D) D (near s))
  have hs : samples s D K ⊆ g ∪ q := by
    rintro z (hz|⟨_,hz⟩)
    · exact Or.inl hz
    · exact Or.inr hz
  have hf : (g ∪ q).Finite := (finite_range _).union (finite_range _)
  refine ⟨hf.subset hs,?_,(ncard_le_ncard hs hf).trans ((ncard_union_le _ _).trans ?_)⟩
  · exact (show g.Nonempty from range_nonempty _).mono (fun _ h => Or.inl h)
  · rw [two_mul]
    exact add_le_add (grid_bound _) (grid_bound _)

theorem candidates (s : Scene) (D : ℝ) (K : ℕ) :
    IsLeast (tests s D K) (estimate s D K) ∧ (tests s D K).ncard ≤ 4*(K+1) := by
  obtain ⟨h1,h2,h3⟩ := size_bound s D K
  obtain ⟨g1,_,g3⟩ := size_bound (flip s) D K
  have ht : (tests s D K).Finite := h1.union g1
  obtain ⟨z,hz⟩ := ht.isCompact.exists_isLeast (h2.mono (fun _ h => Or.inl h))
  refine ⟨by rw [estimate,hz.csInf_eq];exact hz,?_⟩
  exact (ncard_union_le _ _).trans ((Nat.add_le_add h3 g3).trans (by omega))

theorem subset_samples (h : Valid s Y σ) (hd : large Y σ D) (hK : 0 < K) :
    samples s D K ⊆ charts s D := by
  have hp := hd.pos
  rintro _ (⟨j,rfl⟩|⟨hg,j,rfl⟩)
  · have hj := tick_mem hK hd.size.2 (Nat.le_of_lt_succ j.isLt)
    have hq := main_quad h (hd.size.1.trans_le hj.1)
    exact Or.inl ⟨(_,_),⟨hj,(clip (show 0 ≤ 2*D by positivity) _ hq).1⟩,rfl⟩
  · have hj := tick_mem hK hd.size.1.le (Nat.le_of_lt_succ j.isLt)
    have hq := small_quad h hd hg (tick K 0 (r₀ D) j.val)
    exact Or.inr ⟨hg,(_,_),⟨hj,(clip (show -D ≤ D by linarith) _ hq).1⟩,rfl⟩

theorem upper_samples (h : Valid s Y σ) (hd : large Y σ D) (hK : 0 < K)
    {m z : ℝ} (hm : m ∈ lowerBounds (samples s D K)) (hz : z ∈ charts s D) :
    m ≤ z + allowance (Cstar Y σ D) K := by
  have hp := hd.pos
  have hc := (maj_pos h hd).2.2
  rcases hz with ⟨⟨r,L⟩,⟨hr,hl⟩,rfl⟩|⟨hg,⟨r,t⟩,⟨hr,ht⟩,rfl⟩
  · refine grid_upper (g := solve 0 (2*D) (ordinary s)) hK hr
      (by linarith [hd.size.1]) hc (main_curve h hd hl) (fun u hu => ?_) (fun _ hu => hm (Or.inl hu))
    exact (clip (show 0 ≤ 2*D by positivity) _ (main_quad h (hd.size.1.trans_le hu.1))).2 L hl
  · refine grid_upper (g := solve (-D) D (near s)) hK hr
      (by linarith [hd.size.2]) hc (small_curve h hd hg ht) (fun u _ => ?_)
      (fun _ hu => hm (Or.inr ⟨hg,hu⟩))
    exact (clip (show -D ≤ D by linarith) _ (small_quad h hd hg u)).2 t ht

theorem uniform_grid (h : Valid s Y σ) (hd : large Y σ D) (hK : 0 < K) :
    IsLeast (tests s D K) (estimate s D K) ∧ (tests s D K).ncard ≤ 4*(K+1) ∧
    0 ≤ estimate s D K - exactCost s ∧
    estimate s D K - exactCost s ≤ Cstar Y σ D/(4*(K:ℝ)^2) := by
  obtain ⟨ht,hc⟩ := candidates s D K
  obtain ⟨m,hm,he⟩ := minimum h hd
  have ha : (values s).Nonempty := ⟨_,physical h one_pos one_pos⟩
  have eq : exactCost s = m := (isGLB_csInf ha ⟨m,he.1⟩).unique he
  rw [eq]
  refine ⟨ht,hc,sub_nonneg.mpr (ht.mono hm
    (union_subset_union (subset_samples h hd hK) (subset_samples h.swap hd hK))),?_⟩
  have hu : estimate s D K ≤ m + allowance (Cstar Y σ D) K := by
    rcases hm.1 with hi|hi
    · exact upper_samples h hd hK (fun _ ha => ht.2 (Or.inl ha)) hi
    · exact upper_samples h.swap hd hK (fun _ ha => ht.2 (Or.inr ha)) hi
  unfold allowance at hu
  linarith

theorem tracks {ι : Type} [Fintype ι] [Nonempty ι] (s : ι → Scene)
    (h : ∀ i, Valid (s i) Y σ) (hd : large Y σ D) (hK : 0 < K) :
    let n := (Fintype.card ι : ℝ)
    let d := (∑ i, estimate (s i) D K)/n - (∑ i, exactCost (s i))/n
    0 ≤ d ∧ d ≤ Cstar Y σ D/(4*(K:ℝ)^2) := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let f := fun i => estimate (s i) D K - exactCost (s i)
  have hp (i : ι) := (uniform_grid (h i) hd hK).2.2
  have ha : 0 ≤ ∑ i, f i := Finset.sum_nonneg (fun i _ => (hp i).1)
  have hb := Finset.sum_le_card_nsmul Finset.univ f _ (fun i _ => (hp i).2)
  rw [Finset.card_univ,nsmul_eq_mul,mul_comm] at hb
  dsimp only
  rw [← sub_div,← Finset.sum_sub_distrib]
  exact ⟨div_nonneg ha hn.le,(div_le_iff₀ hn).mpr hb⟩
end OSG.Oblique
