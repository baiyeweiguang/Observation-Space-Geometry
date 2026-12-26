import OSGFull.AxialGlobal
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial

theorem depth_bounds (t r : ℝ) (ht : t ∈ window) (hr : r ∈ Ioo (3/4) (9/4)) :
    r ∈ Ioo 0 (1/t) ∧ 7/16 < 1-t*r ∧
    1/r ∈ Ioo (4/9) (4/3) ∧ 1/r-t ∈ Ioo (7/36) (4/3) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hr0 : 0 < r := by linarith [hr.1]
  have hu : t*r < 9/16 := by
    linarith [mul_le_mul_of_nonneg_right ht.2 hr0.le,hr.2]
  have hlo : 4/9 < 1/r := (lt_div_iff₀ hr0).mpr (by linarith [hr.2])
  have hhi : 1/r < 4/3 := (div_lt_iff₀ hr0).mpr (by linarith [hr.1])
  exact ⟨⟨hr0,(lt_div_iff₀ ht0).mpr (by linarith)⟩,by linarith,⟨hlo,hhi⟩,
    by linarith [ht.2],by linarith⟩

theorem uniform_optimum (p A a M : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ha : 1 < a) (hb : a < 2) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ window, ∀ s : ℝ, 0 ≤ s → s < ε →
      optimum p A a t s ∈ Ioo (3/4) (9/4) ∧ 7/16 < 1-t*optimum p A a t s ∧
      value p A a t s < M ∧ ∀ r, value p A a t s ≤ loss p A a t s r ∧
        (value p A a t s = loss p A a t s r ↔ optimum p A a t s = r) := by
  obtain ⟨ε,hε,he⟩ := uniform_good p A a M hp hA ha hb hM
  refine ⟨ε,hε,fun t ht s hs hse => ?_⟩
  obtain ⟨_,_,hr,hv,hm⟩ := he t ht s (by rwa [abs_of_nonneg hs])
  exact ⟨hr,(depth_bounds t _ ht hr).2.1,hv,hm hs⟩

theorem physical_minimum (p A a M : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ha : 1 < a) (hb : a < 2) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ window, ∀ s : ℝ, 0 ≤ s → s < ε →
      let r := optimum p A a t s
      r ∈ Ioo 0 (1/t) ∧ 1/r ∈ Ioo (4/9) (4/3) ∧ 1/r-t ∈ Ioo (7/36) (4/3) ∧
      value p A a t s < M ∧
      sInf (loss p A a t s '' Ioo 0 (1/t)) = value p A a t s ∧
      ∀ u ∈ Ioo 0 (1/t), loss p A a t s u = value p A a t s ↔ u = r := by
  obtain ⟨ε,hε,he⟩ := uniform_optimum p A a M hp hA ha hb hM
  refine ⟨ε,hε,fun t ht s hs hse => ?_⟩
  obtain ⟨hr,_,hv,hm⟩ := he t ht s hs hse
  obtain ⟨hd,_,h1,h2⟩ := depth_bounds t _ ht hr
  refine ⟨hd,h1,h2,hv,IsLeast.csInf_eq ⟨⟨_,hd,rfl⟩,?_⟩,fun u _ => ?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact (hm u).1
  · exact eq_comm.trans ((hm u).2.trans eq_comm)

end OSG.Axial
