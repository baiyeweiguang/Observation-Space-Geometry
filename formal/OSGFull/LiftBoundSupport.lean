import OSGFull.LiftBoundSlice
open Set Matrix OSG.DimBound
noncomputable section
namespace OSG.LiftBound

variable {r d P : ℕ}

def support (T : Set (Space d)) (u : Space d) (y : ℝ) :=
  IsGLB ((fun z => u ⬝ᵥ z) '' T) y

theorem support_closure (T : Set (Space d)) (u : Space d) (y : ℝ) :
    support (closure T) u y ↔ support T u y := by
  unfold support
  rw [isGLB_iff_le_iff,isGLB_iff_le_iff]
  apply forall_congr'
  intro b
  apply iff_congr Iff.rfl
  constructor
  · exact fun h => fun _ hx => h (image_mono subset_closure hx)
  · intro h
    have hc : Continuous (fun z : Space d => u ⬝ᵥ z) := by unfold dotProduct;fun_prop
    have ht : T ⊆ {z | b ≤ u ⬝ᵥ z} := fun z hz => h ⟨z,hz,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact closure_minimal ht (isClosed_le continuous_const hc) hz

theorem support_iff (T : Set (Space d)) (u : Space d) (y : ℝ) :
    support T u y ↔ (∀ z ∈ T, y ≤ u ⬝ᵥ z) ∧
    ∀ ε : ℝ, 0 < ε → ∃ z ∈ T, u ⬝ᵥ z < y + ε := by
  constructor
  · intro h
    refine ⟨fun z hz => h.1 ⟨z,hz,rfl⟩,fun ε he => ?_⟩
    by_contra! hn
    apply (lt_add_of_pos_right y he).not_ge
    apply h.2
    rintro _ ⟨z,hz,rfl⟩
    exact hn z hz
  · rintro ⟨h,e⟩
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      exact h z hz
    · intro b hb
      by_contra! hn
      obtain ⟨z,hz,hb'⟩ := e (b-y) (by linarith)
      have := hb (show u ⬝ᵥ z ∈ (fun z => u ⬝ᵥ z) '' T from ⟨z,hz,rfl⟩)
      linarith

def Lifted (r : ℕ) (T : Set (Space d)) : Prop :=
  ∃ (S : AffineSubspace ℝ (Symmetric r)) (f : Symmetric r →ᵃ[ℝ] Space d),
    T = spectrum S f ∨ T = closure (spectrum S f)

theorem encode_support (T : Set (Space d)) (h : Lifted r T)
    (u : Fin P → Space d) (y : Space P) (hs : ∀ i, support T (u i) (y i)) :
    ∃ c : Code r d, ∀ i, support (decode c) (u i) (y i) := by
  by_cases hp : Nonempty (Fin P)
  · obtain ⟨S,f,hf⟩ := h
    have he (i) : support (spectrum S f) (u i) (y i) := by
      rcases hf with rfl|rfl
      · exact hs i
      · exact (support_closure _ _ _).mp (hs i)
    obtain ⟨i⟩ := hp
    obtain ⟨_,⟨x,hx,_⟩,_⟩ := ((support_iff _ _ _).mp (he i)).2 1 one_pos
    obtain ⟨c,hc⟩ := represent S ⟨x,hx.1⟩ f
    exact ⟨c,hc.symm ▸ he⟩
  · exact ⟨0,fun i => False.elim (hp ⟨i⟩)⟩

theorem quartic (h : P ≤ size r d) (hp : d < P) : P ≤ 2*(d+1)*r^4 := by
  have hr : 1 ≤ r := by
    by_contra! hn
    have : r=0 := by omega
    simp [this,size,triangle] at h
    omega
  have ht : triangle r ≤ r^2 := by
    unfold triangle
    have : r*(r+1) ≤ 2*r^2 := by nlinarith
    omega
  have hr' : 1 ≤ r^2 := one_le_pow₀ hr
  apply h.trans
  calc
    _ ≤ ((d+1)*r^2)*(2*r^2) := Nat.mul_le_mul (by nlinarith) (by omega)
    _ = _ := by ring

end OSG.LiftBound
