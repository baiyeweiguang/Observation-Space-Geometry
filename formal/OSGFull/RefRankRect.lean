import OSGFull.RefRankInduction
open Matrix Module ObsGeom Filter Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]

theorem surjective_iff_rank (A : Matrix P I ℝ) :
    Surjective A.mulVec ↔ A.rank = Fintype.card P := by
  change Surjective A.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top,Matrix.rank,← finrank_pi ℝ]
  exact ⟨fun h => by rw [h,finrank_top],Submodule.eq_top_of_finrank_eq⟩

omit [Fintype P] [Fintype Q] in
theorem restrict_surjective (A : Matrix P I ℝ) (h : Surjective A.mulVec)
    {f : Q → P} (hf : Injective f) : Surjective (A.submatrix f id).mulVec := by
  classical
  intro y
  obtain ⟨v,hv⟩ := h (extend f y 0)
  refine ⟨v,?_⟩
  funext i
  exact (congrFun hv (f i)).trans (hf.extend_apply y 0 i)

omit [Fintype P] [Fintype Q] in
theorem restrict_injective (A : Matrix P I ℝ) (h : Injective A.mulVec)
    {f : Q → P} (hf : Surjective f) : Injective (A.submatrix f id).mulVec := by
  intro v w he
  apply h
  funext i
  obtain ⟨j,rfl⟩ := hf i
  exact congrFun he j

omit [Fintype I] [Fintype P] [Fintype Q] in
theorem parallel_sub (C : I → V3) (X : P → V3) (f : Q → P) :
    parallel C (X ∘ f) =
      (parallel C X).submatrix (fun p : Q × Axis => (f p.1,p.2)) id := rfl

omit [Fintype P] in
theorem width_value (C : I → V3) (X : P → V3)
    (h : Injective (parallel C X).mulVec) :
    (parallel C X).rank = 6 * Fintype.card I := by
  rw [(injective_iff_rank _).mp h]
  simp [DOF,Axis]
  ring

theorem height_value (C : I → V3) (X : P → V3)
    (h : Surjective (parallel C X).mulVec) :
    (parallel C X).rank = 3 * Fintype.card P := by
  rw [(surjective_iff_rank _).mp h]
  simp [Axis,mul_comm]

def attained (t n : ℕ) :=
  ∃ (C : Fin t → V3) (X : Fin n → V3),
    (∀ a i, (X a - C i) 2 ≠ 0) ∧ (parallel C X).rank = cap t n

theorem single_value (n : ℕ) : cap 1 n = min 6 (2*n) := by unfold cap; omega

theorem multi_value (t n : ℕ) (ht : 2 ≤ t) : cap t n = min (6*t) (3*n) := by
  have hn : 3*n ≤ 2*n*t := by nlinarith
  unfold cap
  rw [min_eq_left hn]

theorem extend_points {t m n : ℕ} (h : witness t m) (hm : 0 < m) (hn : m ≤ n)
    (he : cap t n = 6*t) : attained t n := by
  obtain ⟨C,X,hc⟩ := h
  letI : NeZero m := ⟨hm.ne'⟩
  let f : Fin n → Fin m := invFun (Fin.castLE hn)
  have hf : Surjective f := invFun_surjective (Fin.castLE_injective hn)
  have hs : Surjective (fun p : Fin n × Axis => (f p.1,p.2)) := by
    rintro ⟨i,j⟩
    obtain ⟨k,rfl⟩ := hf i
    exact ⟨(k,j),rfl⟩
  have hi : Injective (parallel C (X ∘ f)).mulVec := by
    rw [parallel_sub]
    exact restrict_injective (parallel C X) hc.inj hs
  exact ⟨C,X ∘ f,fun a i => hc.depth (f a) i,by rw [width_value _ _ hi,Fintype.card_fin,he]⟩

theorem multi (t n : ℕ) (ht : 2 ≤ t) : attained t n := by
  by_cases h : 2*t ≤ n
  · exact extend_points (square t ht) (by omega) h (by rw [multi_value t n ht]; omega)
  obtain ⟨C,X,hc⟩ := square t ht
  have hs : Surjective (parallel C X).mulVec := by
    rw [surjective_iff_rank,width_value _ _ hc.inj,Fintype.card_fin]
    simp [Axis]
    ring
  let f : Fin n → Fin (2*t) := Fin.castLE (by omega)
  have hf : Injective f := Fin.castLE_injective _
  have hi : Injective (fun p : Fin n × Axis => (f p.1,p.2)) := by
    intro a b he
    exact Prod.ext (hf (congrArg Prod.fst he)) (congrArg (fun r : Fin (2*t) × Axis => r.2) he)
  have hg : Surjective (parallel C (X ∘ f)).mulVec := by
    rw [parallel_sub]
    exact restrict_surjective (parallel C X) hs hi
  refine ⟨C,X ∘ f,fun a i => hc.depth (f a) i,?_⟩
  rw [height_value _ _ hg,Fintype.card_fin,multi_value _ _ ht]
  omega

end OSG.RefRank
