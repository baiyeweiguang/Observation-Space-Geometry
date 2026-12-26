import OSGFull.LiftBoundRank
import OSGFull.ResponseComplete
open Set Filter Asymptotics OSG.Responses OSG.Axial
noncomputable section
namespace OSG.LiftBound

def Realizes (r d : ℕ) {p n : ℕ} (s : Space p) (M : ℝ) (t : Space n)
    (V : Set (Data n p)) :=
  ∃ u : Fin n → Space d,
    ∀ x ∈ V, ∃ T, Lifted r T ∧ ∀ i, support T (u i) (score s M t x i)

/-- The lower bound holds already on the regular physical test family.
The support directions may be chosen after the cameras and test poses. -/
theorem physical (k n : ℕ) (M : ℝ) (hk : 3 ≤ k) (hn : 1 ≤ n) (hM : 0 < M) :
    ∃ s : Space (k-1), Function.Injective s ∧ ∃ t : Space n,
      (∀ i, t i ∈ window) ∧ ∃ V : Set (Data n (k-1)), (∀ x ∈ V, good s M x) ∧
        limits V (score s M t) ∧
        ∀ r d : ℕ, Realizes r d s M t V → n ≤ (r*(r+1)/2+d)*(r*(r+1)/2+1) := by
  obtain ⟨_,s,hi,t,ht,V,hv,⟨U,ho,hu,hr⟩,hl⟩ := three_view k n M hk hn hM
  refine ⟨s,hi,t,ht,V,hv,hl,?_⟩
  rintro r d ⟨u,h⟩
  exact response_bound ho hu _ hr u h

/-- Asymptotic form for a lift scheme covering all the physical families. -/
theorem physical_growth (k d : ℕ) (r : ℕ → ℕ) (M : ℝ) (hk : 3 ≤ k) (hM : 0 < M)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ s : Space (k-1), Function.Injective s →
      ∀ t : Space n, (∀ i, t i ∈ window) →
        Realizes (r n) d s M t {x | good s M x}) :
    (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) =O[atTop] (fun n => (r n:ℝ)) := by
  apply growth d
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨s,hi,t,ht,V,hv,_,hb⟩ := physical k n M hk hn hM
  obtain ⟨u,hu⟩ := h n hn s hi t ht
  exact hb (r n) d ⟨u,fun x hx => hu x (hv x hx)⟩

end OSG.LiftBound
