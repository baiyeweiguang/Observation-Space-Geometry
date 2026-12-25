import ObsGeom.Shape

/-! Exact multiview statements. The sparse version keeps shared world landmarks.
The complete version needs only an array of positive depths. -/
noncomputable section
namespace ObsGeom
open Matrix
variable {ι κ : Type*}

def Good (P : ι → V3) (o i k : ι) := areaSq (off P o i) (off P o k) ≠ 0

def Seen (P : ι → V3) (x y : ι → ℝ) : Prop :=
  ∃ R : M3, Proper R ∧ ∃ t : V3, ∀ j,
    let p := R *ᵥ P j + t
    0 < p 2 ∧ p 0 / p 2 = x j ∧ p 1 / p 2 = y j

theorem same_good {P Q : ι → V3} {o i k : ι}
    (h : SameShape P Q o i k) (g : Good P o i k) : Good Q o i k := by
  rcases h with ⟨aa,ab,bb,_⟩
  unfold Good areaSq at *
  rw [← aa, ← ab, ← bb]
  exact g

theorem same_from_common {P Q T : ι → V3} {o i k : ι}
    (hq : SameShape P Q o i k) (ht : SameShape P T o i k) : SameShape Q T o i k := by
  rcases hq with ⟨a,b,c,d⟩
  rcases ht with ⟨e,f,g,h⟩
  exact ⟨a.symm.trans e, b.symm.trans f, c.symm.trans g, fun j => (d j).symm.trans (h j)⟩

def cloud (x y z : κ → ι → ℝ) (v : κ) (j : ι) : V3 := liftRay (x v j) (y v j) (z v j)

/-- All cameras see all landmarks. The reference view r is arbitrary. -/
theorem full_visibility (o i k : ι) (r : κ) (x y : κ → ι → ℝ) :
    (∃ P, Good P o i k ∧ ∀ v, Seen P (x v) (y v)) ↔
    ∃ z : κ → ι → ℝ, (∀ v j, 0 < z v j) ∧ Good (cloud x y z r) o i k ∧
      ∀ v, SameShape (cloud x y z r) (cloud x y z v) o i k := by
  constructor
  · rintro ⟨P,hg,hv⟩
    have hs := fun v => (camera_iff_shape P o i k hg (x v) (y v)).mp (hv v)
    choose z hp h using hs
    exact ⟨z,hp,same_good (h r) hg,fun v => same_from_common (h r) (h v)⟩
  · rintro ⟨z,hp,hg,hv⟩
    refine ⟨cloud x y z r,hg,fun v => ?_⟩
    exact (camera_iff_shape _ o i k hg _ _).mpr ⟨z v,hp v,hv v⟩

/-- Arbitrary per-view observation sets T v and track IDs idAt v j. -/
theorem sparse_visibility (T : κ → Type*) (idAt : ∀ v, T v → ι)
    (o i k : ∀ v, T v) (x y : ∀ v, T v → ℝ) (P : ι → V3)
    (g : ∀ v, Good (P ∘ idAt v) (o v) (i v) (k v)) :
    (∀ v, Seen (P ∘ idAt v) (x v) (y v)) ↔
    ∃ z : ∀ v, T v → ℝ, (∀ v j, 0 < z v j) ∧
      ∀ v, SameShape (P ∘ idAt v) (fun j => liftRay (x v j) (y v j) (z v j))
        (o v) (i v) (k v) := by
  constructor
  · intro hv
    have hs := fun v =>
      (camera_iff_shape _ _ _ _ (g v) (x v) (y v)).mp (hv v)
    choose z hp h using hs
    exact ⟨z,hp,h⟩
  · rintro ⟨z,hp,h⟩ v
    exact (camera_iff_shape _ _ _ _ (g v) (x v) (y v)).mpr ⟨z v,hp v,h v⟩

/-- Necessary scale-synchronization test for an overlapping pair of tiles. -/
theorem depth_rectangle (a b s t : ℝ) :
    (a+s) + (b+t) = (a+t) + (b+s) := by ring

/-- On a full rectangle, the test is also sufficient. -/
theorem depth_rectangle_iff (d : κ → ι → ℝ) (r : κ) (o : ι) :
    (∀ v j, d v j + d r o = d v o + d r j) ↔
    ∃ a : κ → ℝ, ∃ s : ι → ℝ, ∀ v j, d v j = a v + s j := by
  constructor
  · intro h
    refine ⟨fun v => d v o - d r o,d r,fun v j => ?_⟩
    have hv := h v j
    rw [eq_sub_iff_add_eq.mpr hv]
    ring
  · rintro ⟨a,s,h⟩ v j
    simp only [h]
    ring
end ObsGeom
