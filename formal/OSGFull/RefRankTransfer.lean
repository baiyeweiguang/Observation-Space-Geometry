import OSGFull.RefRankBeyond
import OSGFull.RefRankPropagate
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable [DecidableEq K] [DecidableEq P] {z : Params K → Points P} {F : Params K → ℝ}

def blockXY (L R : Finset K) (F : Params K → ℝ) (x : Params K) :
    Matrix (↥L × DOF) (↥R × DOF) ℝ :=
  Matrix.of fun i j => second F x (basisVector j.1.val j.2) (basisVector i.1.val i.2)

def singletonIndex (i : K) : DOF ≃ (↥({i} : Finset K) × DOF) where
  toFun d := (⟨i,Finset.mem_singleton_self i⟩,d)
  invFun a := a.2
  left_inv _ := rfl
  right_inv a := Prod.ext (Subtype.ext (Finset.mem_singleton.mp a.1.property).symm) rfl

theorem Profile.transfer (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) (A : Cut K) (i : K)
    (hi : A.1 = {i} ∨ A.1ᶜ = {i})
    (hS : Function.Surjective
      (side (fun j : ↥({i}ᶜ : Finset K) => j.val) (orientation s) (sight s)).mulVec)
    (hm : ∃ᶠ x in 𝓝 0, (mixedLeft s x (z x) i).rank = 3 * Fintype.card P) :
    ∃ᶠ x in 𝓝 0, (cutMatrix A F x).rank = 3 * Fintype.card P := by
  let u := fun j : ↥({i}ᶜ : Finset K) => j.val
  apply (hm.and_eventually ((h.near hs).and (h.surj_near hs he u hS))).mono
  rintro x ⟨hM,⟨hF,hh⟩,hZ⟩
  have hb : (blockXY {i} {i}ᶜ F x).submatrix (singletonIndex i) (Equiv.refl _) =
      (mixedLeft s x (z x) i)ᵀ * pointResponse u z x := by
    ext d j
    have hn : i ≠ j.1.val := fun h' => (Finset.mem_compl.mp j.1.property)
      (Finset.mem_singleton.mpr h'.symm)
    exact hh i j.1.val hn d j.2
  have hr : (blockXY {i} {i}ᶜ F x).rank = 3 * Fintype.card P := by
    rw [← (blockXY {i} {i}ᶜ F x).rank_submatrix (singletonIndex i) (Equiv.refl _),
      hb,contracted _ _ hZ,hM]
  change (blockXY A.1 A.1ᶜ F x).rank = _
  rcases hi with e|e
  · rw [e,hr]
  · have ht : blockXY A.1 A.1ᶜ F x = (blockXY A.1ᶜ A.1 F x)ᵀ := by
      ext j k
      exact symm_second hF (basisVector k.1.val k.2) (basisVector j.1.val j.2)
    have hl : A.1 = {i}ᶜ := by rw [← e,compl_compl]
    rw [ht,rank_transpose,e,hl,hr]

end OSG.RefRank
