import OSGFull.SquareRoot
noncomputable section
open Matrix OSG.Flow
namespace OSG.Dual
variable {n T : Type} [Fintype n] [DecidableEq n] [Fintype T]
variable {κ : T → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

def stiffness (K : ∀ i, Matrix (κ i) (κ i) ℝ) (G : ∀ i, Matrix (κ i) n ℝ) :=
  ∑ i, (G i)ᵀ * (K i)⁻¹ * G i
def energy (K : ∀ i, Matrix (κ i) (κ i) ℝ) (l : ∀ i, X (κ i)) :=
  ∑ i, l i ⬝ᵥ K i *ᵥ l i
def action (G : ∀ i, Matrix (κ i) n ℝ) (l : ∀ i, X (κ i)) :=
  ∑ i, (G i)ᵀ *ᵥ l i

omit [DecidableEq n] in
theorem width (K R : ∀ i, Matrix (κ i) (κ i) ℝ) (G : ∀ i, Matrix (κ i) n ℝ)
    (hr : ∀ i, (R i).PosDef ∧ (R i)ᵀ = R i ∧ R i * R i = K i)
    (l : ∀ i, X (κ i)) (a h : X n) (he : action G l = h) :
    let z := fun i => R i *ᵥ l i - (R i)⁻¹ *ᵥ G i *ᵥ a
    energy K l - Query.score (stiffness K G) h a = ∑ i, z i ⬝ᵥ z i := by
  dsimp only
  rw [← he,energy,Query.score,action,stiffness,Matrix.sum_mulVec,sum_dotProduct,
    dotProduct_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := norm_formula (K i) (R i) (hr i).1 (hr i).2.1 (hr i).2.2 (l i) (G i *ᵥ a)
  rw [hh,mulVec_transpose,← dotProduct_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec a,← mulVec_transpose,transpose_transpose]
  ring

omit [DecidableEq n] in
theorem weak_duality (K R : ∀ i, Matrix (κ i) (κ i) ℝ) (G : ∀ i, Matrix (κ i) n ℝ)
    (hr : ∀ i, (R i).PosDef ∧ (R i)ᵀ = R i ∧ R i * R i = K i)
    (l : ∀ i, X (κ i)) (a h : X n) (he : action G l = h) :
    Query.score (stiffness K G) h a ≤ energy K l := by
  apply sub_nonneg.mp
  rw [width K R G hr l a h he]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem complementary (K : ∀ i, Matrix (κ i) (κ i) ℝ) (G : ∀ i, Matrix (κ i) n ℝ)
    (hk : ∀ i, (K i).PosDef) (hh : (stiffness K G).PosDef) (h : X n) :
    let H := stiffness K G
    let d := H⁻¹ *ᵥ h
    let p := fun i => (K i)⁻¹ *ᵥ G i *ᵥ d
    action G p = h ∧ energy K p = h ⬝ᵥ d ∧
    Query.score H h d = h ⬝ᵥ d ∧
    ∃ R : ∀ i, Matrix (κ i) (κ i) ℝ,
      (∀ i, (R i).PosDef ∧ (R i)ᵀ = R i ∧ R i * R i = K i) ∧
      ∀ (a : X n) (l : ∀ i, X (κ i)), action G l = h →
        let z := fun i => R i *ᵥ l i - (R i)⁻¹ *ᵥ G i *ᵥ a
        Query.score H h a ≤ h ⬝ᵥ d ∧ h ⬝ᵥ d ≤ energy K l ∧
        energy K l - Query.score H h a = ∑ i, z i ⬝ᵥ z i := by
  choose R hr using fun i => root _ (hk i)
  let H := stiffness K G
  let d := H⁻¹ *ᵥ h
  let p := fun i => (K i)⁻¹ *ᵥ G i *ᵥ d
  have hd : H *ᵥ d = h := by
    unfold d
    rw [mulVec_mulVec,mul_nonsing_inv H ((isUnit_iff_isUnit_det _).mp hh.isUnit),one_mulVec]
  have hp : action G p = h := by
    refine Eq.trans ?_ hd
    simp only [H,action,stiffness,p,Matrix.sum_mulVec,← mulVec_mulVec]
  have he : energy K p = h ⬝ᵥ d := by
    rw [← hp,action,sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : K i *ᵥ p i = G i *ᵥ d := by
      unfold p
      rw [mulVec_mulVec _ (K i),mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
        (hk i).isUnit),one_mulVec]
    rw [hi,mulVec_transpose,← dotProduct_mulVec]
  have hs : Query.score H h d = h ⬝ᵥ d := by
    rw [Query.score,hd,dotProduct_comm d h]
    ring
  refine ⟨hp,he,hs,R,hr,fun a l hl => ⟨?_,?_,width K R G hr l a h hl⟩⟩
  · exact (weak_duality K R G hr p a h hp).trans_eq he
  · exact hs.symm.le.trans (weak_duality K R G hr l d h hl)
end OSG.Dual
