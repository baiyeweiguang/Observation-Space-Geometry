import OSGFull.ObserverGeneric
noncomputable section
open Module Set Filter
open scoped Topology
namespace OSG.Masks
variable {K I : Type} [Fintype K]

def ratio (b l : Cov K) (x : Center K) := l x / b x

theorem ratio_row {b : Cov K} {x : Center K} (hb : b x ≠ 0) (l : Cov K) :
    b x • fderiv ℝ (ratio b l) x = remove x b l := by
  have hd : DifferentiableAt ℝ (ratio b l) x := by
    have h : ContDiffAt ℝ 1 (ratio b l) x := by unfold ratio;fun_prop (disch := assumption)
    exact h.differentiableAt le_rfl
  have he : l =ᶠ[𝓝 x] (⇑b * ratio b l) := by
    filter_upwards [b.continuous.continuousAt.eventually_ne hb] with y hy
    exact (mul_div_cancel₀ (l y) hy).symm
  have h := (b.hasFDerivAt.mul hd.hasFDerivAt).congr_of_eventuallyEq he
  exact eq_sub_of_add_eq (h.unique l.hasFDerivAt)

def jacobian (S : I → Set K) (x : Center K) (b : I → Cov K) :=
  ⨆ i, Submodule.span ℝ ((fun l => fderiv ℝ (ratio (b i) l) x) '' raw (S i))

theorem same_span (S : I → Set K) (x : Center K) (b : I → Cov K)
    (hb : ∀ i, pivot (S i) x (b i)) : jacobian S x b = matrixRows S x b := by
  apply iSup_congr
  intro i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    have h := Submodule.subset_span (R := ℝ) (mem_image_of_mem (remove x (b i)) hl)
    rw [← ratio_row (hb i).2] at h
    simpa [smul_smul,(hb i).2] using (Submodule.span ℝ _).smul_mem (b i x)⁻¹ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    rw [← ratio_row (hb i).2]
    exact (Submodule.span ℝ _).smul_mem _ (Submodule.subset_span ⟨l,hl,rfl⟩)

theorem quotient_dimension [Fintype I] (S : I → Set K) (hS : ∀ i, (S i).Nontrivial) :
    ∃ Ω : Set (Center K), IsOpen Ω ∧ Dense Ω ∧ ∀ x ∈ Ω,
      Function.Injective x ∧ (∃ b : I → Cov K, ∀ i, pivot (S i) x (b i)) ∧
      ∀ b : I → Cov K, (∀ i, pivot (S i) x (b i)) →
        IsLeast (range (tariff S)) (finrank ℝ (jacobian S x b)) := by
  obtain ⟨Ω,ho,hd,h⟩ := translation S hS
  refine ⟨Ω,ho,hd,fun x hx => ⟨(h x hx).1,(h x hx).2.1,fun b hb => ?_⟩⟩
  rw [same_span S x b hb]
  exact (h x hx).2.2 b hb

end OSG.Masks
