import OSGFull.LiftBoundAlgebraic
open Set Polynomial Matrix OSG.DimBound
noncomputable section
namespace OSG.LiftBound

variable {R : Type} [CommRing R] {r d : ℕ}

theorem Tame.iff {F G : (R →+* ℝ) → Prop} (h : Tame F) (g : Tame G) :
    Tame (fun e => F e ↔ G e) :=
  Guarded.imp (Guarded.and h g) fun _ _ hs s t => iff_congr (hs.1 s t) (hs.2 s t)

theorem psd_iff (x : Symmetric r) :
    (mat x).PosSemidef ↔ ∀ y : Fin r → ℝ,
      0 ≤ ∑ i, y i * (∑ j, x s(i,j) * y j) := by
  have h (y : Fin r → ℝ) : star y ⬝ᵥ (mat x) *ᵥ y =
      ∑ i, y i * (∑ j, x s(i,j) * y j) := by
    rw [star_trivial]
    rfl
  have hm : (mat x).IsHermitian := IsHermitian.ext
    (fun i j => by rw [star_trivial];exact (mat_symm x).apply i j)
  exact ⟨fun hs y => (h y) ▸ hs.dotProduct_mulVec_nonneg y,
    fun hs => PosSemidef.of_dotProduct_mulVec_nonneg hm (fun y => by rw [h];exact hs y)⟩

theorem tame_psd (x : Coord r → R) :
    Tame (fun e => (mat (fun i => e (x i))).PosSemidef) := by
  simp only [psd_iff]
  apply tame_vector
  intro A _ φ y
  simpa only [map_zero,map_sum,map_mul,RingHom.comp_apply] using
    tame_le (0:A) (∑ i, y i * (∑ j, φ (x s(i,j)) * y j))

def bound (c : Code r d) (u : Space d) (b : ℝ) :=
  b ∈ lowerBounds ((fun z => u ⬝ᵥ z) '' decode c)

theorem bound_iff (c : Code r d) (u : Space d) (b : ℝ) :
    bound c u b ↔ ∀ x : Symmetric r,
      ((∀ i, read c x (.inl i)=0) ∧ (mat x).PosSemidef) → b ≤ u ⬝ᵥ out c x := by
  constructor
  · exact fun h x hx => h ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro h _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h x hx

theorem tame_bound (c : Entry r d → R) (u : Fin d → R) (b : R) :
    Tame (fun e => bound (fun i => e (c i)) (fun j => e (u j)) (e b)) := by
  simp only [bound_iff]
  apply tame_vector
  intro A _ φ x
  let row (j : Row r d) := φ (c (j,none)) + ∑ i, φ (c (j,some i))*x i
  have he (e : A →+* ℝ) (j : Row r d) : e (row j) =
      read (fun i => (e.comp φ) (c i)) (fun i => e (x i)) j := by
    simp only [row,map_add,map_sum,map_mul,read,RingHom.comp_apply]
  have ha := Tame.all (fun i : Coord r => fun e => e (row (.inl i))=0)
    (fun i => tame_eq (row (.inl i)))
  have hb := tame_le (φ b) (∑ j, φ (u j) * row (.inr j))
  apply ((ha.conj (tame_psd x)).impl hb).congr
  intro e
  simp only [map_sum,map_mul,he,out,dotProduct,RingHom.comp_apply]

theorem tame_support (c : Entry r d → R) (u : Fin d → R) (y : R) :
    Tame (fun e => support (decode (fun i => e (c i))) (fun j => e (u j)) (e y)) := by
  simp only [support,isGLB_iff_le_iff]
  apply tame_all
  exact (tame_le X (C y)).iff
    (tame_bound (fun i => C (c i)) (fun j => C (u j)) X)

/-- A finite lower support value is algebraic in the affine parameters
and test direction. Neither boundedness of the spectrahedron nor attainment
of the infimum is assumed. -/
theorem support_algebraic (R : Type) [CommRing R] [Algebra R ℝ]
    (c : Code r d) (u : Space d) (y : ℝ)
    (hc : ∀ i, c i ∈ range (algebraMap R ℝ)) (hu : ∀ j, u j ∈ range (algebraMap R ℝ))
    (hy : support (decode c) u y) : IsAlgebraic R y := by
  choose c' hc' using hc
  choose u' hu' using hu
  let H := fun e : R[X] →+* ℝ =>
    support (decode (fun i => e (C (c' i)))) (fun j => e (C (u' j))) (e X)
  have he (z) : H (extend (algebraMap R ℝ) z) ↔ support (decode c) u z := by
    have h (a : R) : extend (algebraMap R ℝ) z (C a) = algebraMap R ℝ a := eval₂_C _ _
    simp only [H,h,extend_X,hc',hu']
  apply isolated R H (tame_support (fun i => C (c' i)) (fun j => C (u' j)) X) y ((he y).mpr hy)
  exact fun z hz => IsGLB.unique ((he z).mp hz) hy

end OSG.LiftBound
