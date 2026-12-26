import OSGFull.ObserverPrice
open Module Set OSG.Hyperplane
noncomputable section
namespace OSG.Masks
variable {K I : Type} [Fintype K]

def raw (S : Set K) : Set (Cov K) :=
  {l | ∃ a ∈ S, ∃ b ∈ S, ∃ r, l = cov (diff a b r)}

theorem displacement_span (S : Set K) : displacements S = Submodule.span ℝ (raw S) := by
  unfold displacements rows
  rw [Submodule.map_span]
  congr 1
  ext l
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,r,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,r,rfl⟩
  · rintro ⟨a,ha,b,hb,r,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,r,rfl⟩,rfl⟩

def pivot (S : Set K) (x : Center K) (b : Cov K) := b ∈ raw S ∧ b x ≠ 0

theorem exists_pivot {S : Set K} (hS : S.Nontrivial) {x : Center K}
    (hx : Function.Injective x) : ∃ b, pivot S x b := by
  obtain ⟨a,ha,b,hb,h⟩ := hS
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (hx.ne h)
  exact ⟨cov (diff a b r),⟨a,ha,b,hb,r,rfl⟩,sub_ne_zero.mpr hr⟩

def remove (x : Center K) (b : Cov K) : Cov K →ₗ[ℝ] Cov K where
  toFun l := l - (l x / b x) • b
  map_add' := by
    intro l r
    simp only [ContinuousLinearMap.add_apply,add_div,add_smul]
    abel
  map_smul' := by
    intro r l
    simp [smul_sub,smul_smul,mul_div_assoc]

theorem pivot_span {S : Set K} {x : Center K} {b : Cov K} (hb : pivot S x b) :
    Submodule.span ℝ (remove x b '' raw S) = slice (displacements S) (evaluation x) := by
  rw [← Submodule.map_span,← displacement_span]
  have h : b ∈ displacements S := by
    rw [displacement_span]
    exact Submodule.subset_span hb.1
  apply le_antisymm
  · rintro _ ⟨l,hl,rfl⟩
    refine ⟨(displacements S).sub_mem hl ((displacements S).smul_mem _ h),?_⟩
    change l x - l x / b x * b x = 0
    rw [div_mul_cancel₀ _ hb.2,sub_self]
  · intro l hl
    have h0 : l x = 0 := hl.2
    exact ⟨l,hl.1,by simp [remove,h0]⟩

def matrixRows (S : I → Set K) (x : Center K) (b : I → Cov K) :=
  ⨆ i, Submodule.span ℝ (remove x (b i) '' raw (S i))

theorem stacked (S : I → Set K) (x : Center K) (b : I → Cov K)
    (h : ∀ i, pivot (S i) x (b i)) :
    matrixRows S x b = slices (displacements ∘ S) (evaluation x) := by
  exact iSup_congr fun i => pivot_span (h i)
end OSG.Masks
