import OSGFull.RefRankTriangulation
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P I J : Type} [Fintype I] [Fintype P] [Nonempty I]

theorem feature_exists :
    ∃ (C : I → V3) (X : P → V3),
      (∀ a i, (X a - C i) 2 ≠ 0) ∧
      (parallel C X).rank = cap (Fintype.card I) (Fintype.card P) := by
  obtain ⟨C,X,hd,he⟩ := feature_rank (Fintype.card I) (Fintype.card P) Fintype.card_pos
  let f := Fintype.equivFin I
  let g := Fintype.equivFin P
  refine ⟨C ∘ f,X ∘ g,fun a i => hd (g a) (f i),?_⟩
  exact ((parallel C X).rank_submatrix (Equiv.prodCongr g (Equiv.refl Axis))
    (Equiv.prodCongr f (Equiv.refl DOF))).trans he

variable [Fintype K]

theorem side_generic {f : I → K} {m : K → K} (hf : Injective f) (hm : ∀ i, m (f i) = f i) :
    Generic (fun p : Layout K P => (side f (identityRot K) (rays m p)).rank =
      cap (Fintype.card I) (Fintype.card P)) := by
  obtain ⟨C,X,hd,he⟩ := feature_exists (I := I) (P := P)
  let x : Layout K P := (C ∘ invFun f,X)
  have hq (a : P) (k : K) : rays m x a k 2 ≠ 0 := hd a _
  have hz : side f (identityRot K) (rays m x) = parallel C X := by
    ext a i
    simp only [side,rays,block,parallel,identityRot,x,Matrix.of_apply,Function.comp_apply,hm,
      leftInverse_invFun hf _]
  have hg := side_rat (U := fun _ => identityRot K) (z := rays m) f
    (unit_rat x) (rays_rat m x) hq
  apply hg.maximal.mono
  intro y hy
  rw [hz,he] at hy
  exact le_antisymm (side_bound _ _ _) hy

omit [Fintype P] in
theorem duplicate_map {f : I → K} {g : I → K} (hf : Injective f) (hg : Injective g)
    (hd : ∀ i j, f i ≠ g j) (hK : 3 ≤ Fintype.card K) :
    ∃ m : K → K, (∀ i, m (f i) = f i) ∧ (∀ i, m (g i) = f i) ∧
      ∃ a b, m a ≠ m b := by
  classical
  let m (k : K) := if k ∈ range g then f (invFun g k) else k
  have hl (i : I) : m (f i) = f i := by
    have hn : f i ∉ range g := by rintro ⟨j,hj⟩; exact hd i j hj.symm
    exact if_neg hn
  have hr (i : I) : m (g i) = f i := by
    simp only [m,if_pos (mem_range_self i),leftInverse_invFun hg _]
  refine ⟨m,hl,hr,?_⟩
  by_contra! h
  obtain ⟨i⟩ := ‹Nonempty I›
  have hs : Finset.univ ⊆ ({f i,g i} : Finset K) := by
    intro k _
    have he := (h k (f i)).trans (hl i)
    by_cases hk : k ∈ range g
    · obtain ⟨j,rfl⟩ := hk
      have hji : j = i := hf ((hr j).symm.trans he)
      simp [hji]
    · have he' : k = f i := (show m k = k from if_neg hk).symm.trans he
      simp [he']
  have hle := Finset.card_le_card hs
  simp [hd] at hle
  omega

variable [DecidableEq P] [Fintype J]

theorem mixed_witness {f : I → K} {g : J → K} (hf : Injective f) (hg : Injective g)
    (hd : ∀ i j, f i ≠ g j) (hK : 3 ≤ Fintype.card K)
    (hl : Fintype.card I ≤ Fintype.card J) :
    ∃ p : Layout K P, (∀ a k, rays id p a k 2 ≠ 0) ∧
      Injective (stack (identityRot K) (rays id p)).mulVec ∧
      (crossBlock f g (identityRot K) (rays id p)).rank =
        cap (Fintype.card I) (Fintype.card P) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hl
  obtain ⟨m,hf',hg',i,j,hij⟩ := duplicate_map hf (hg.comp e.injective)
    (fun a b => hd a (e b)) hK
  have hw := (regular_generic (P := P) hij).and (side_generic hf hf')
  obtain ⟨x,_,hx⟩ := hw.in_open isOpen_univ univ_nonempty
  obtain ⟨⟨hn,hi⟩,he⟩ := hx.self_of_nhds
  let p : Layout K P := (x.1 ∘ m,x.2)
  have hp : rays id p = rays m x := rfl
  refine ⟨p,?_⟩
  rw [hp]
  refine ⟨hn,hi,(cross_copy (f := f) (g := g) (q := rays m x) (U := identityRot K) e (fun _ => rfl) ?_ hi).trans he⟩
  intro a b
  change x.2 a - x.1 (m ((g ∘ e) b)) = x.2 a - x.1 (m (f b))
  rw [hg',hf']

end OSG.RefRank
