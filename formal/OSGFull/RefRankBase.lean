import OSGFull.RefRankCast
import OSGFull.RefRankCert1
import OSGFull.RefRankCert2
import OSGFull.RefRankCert3
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {I P J Q : Type} [Fintype I] [Fintype P] [Fintype J] [Fintype Q]

omit [Fintype P] in
theorem injective_iff_rank (A : Matrix P I ℝ) :
    Function.Injective A.mulVec ↔ A.rank = Fintype.card I := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  change Function.Injective A.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero,Matrix.rank]
  omega

theorem gram_ne_iff [DecidableEq I] (A : Matrix P I ℝ) :
    (Aᵀ * A).det ≠ 0 ↔ Function.Injective A.mulVec := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,injective_iff_rank,
    Matrix.rank_transpose_mul_self,injective_iff_rank]

theorem injective_near (A : ℝ → Matrix P I ℝ)
    (h : ∀ i j, ContDiffAt ℝ ω (fun t => A t i j) 0)
    (h0 : Function.Injective (A 0).mulVec) :
    ∀ᶠ t in 𝓝 0, Function.Injective (A t).mulVec := by
  classical
  have hn : AnalyticAt ℝ (fun t => ((A t)ᵀ * A t).det) 0 := by
    apply LocalFamily.analytic_det
    intro i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum fun k _ => (h k i).mul (h k j)
  exact (hn.continuousAt.eventually_ne ((gram_ne_iff _).mpr h0)).mono
    fun _ he => (gram_ne_iff _).mp he

structure Full (C : I → V3) (X : P → V3) : Prop where
  inj : Function.Injective (parallel C X).mulVec
  depth : ∀ a i, (X a - C i) 2 ≠ 0

def witness (t n : ℕ) := ∃ (C : Fin t → V3) (X : Fin n → V3), Full C X

omit [Fintype P] [Fintype Q] in
theorem Full.relabel {C : I → V3} {X : P → V3} (h : Full C X) (f : J ≃ I) (g : Q ≃ P) :
    Full (C ∘ f) (X ∘ g) := by
  refine ⟨(injective_iff_rank _).mpr ?_,fun a i => h.depth (g a) (f i)⟩
  let e := Equiv.prodCongr f (Equiv.refl DOF)
  let d := Equiv.prodCongr g (Equiv.refl Axis)
  exact ((parallel C X).rank_submatrix d e).trans
    (((injective_iff_rank _).mp h.inj).trans (Fintype.card_congr e).symm)

theorem witnessed {C : I → V3} {X : P → V3} (h : Full C X)
    {t n : ℕ} (ht : Fintype.card I = t) (hn : Fintype.card P = n) : witness t n :=
  ⟨_,_,h.relabel (Fintype.equivOfCardEq ((Fintype.card_fin _).trans ht.symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans hn.symm))⟩

theorem template {t n : ℕ} {C : Fin t → XYZ ℤ} {X : Fin n → XYZ ℤ}
    {L : Col t → Row n → ℤ} {d : ℤ}
    (hd : depthsOK C X = true) (hn : d ≠ 0) (h : checks C X L d = true) :
    witness t n := by
  obtain ⟨hi,hp⟩ := from_cert hd hn h
  exact ⟨_,_,hi,fun a i => (hp a i).ne'⟩

theorem single : witness 1 3 := template depths1 (by decide) cert1
theorem double : witness 2 4 := template depths2 (by decide) cert2
theorem triple : witness 3 6 := template depths3 (by decide) cert3

end OSG.RefRank
