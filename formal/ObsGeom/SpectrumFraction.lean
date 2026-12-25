import ObsGeom.SpectrumAlgebra
/-! A guarded rational harmonic atom. Its strict signs and a positive
    denominator are checked before a branch can contribute. -/
noncomputable section
namespace ObsGeom
variable {I J K Y : Type*} [Fintype I] [Fintype J] [Fintype K]

structure SFAtom (I : Type*) where
  p : I → ℝ
  q : I → ℝ
  guards : Set (I → ℝ)

def sfOn (a : SFAtom I) (x : I → ℝ) :=
  0 < saEval a.q x ∧ ∀ g ∈ a.guards, 0 < saEval g x

def sfValue (a : SFAtom I) (x : I → ℝ) := saEval a.p x / saEval a.q x

def sfQuery (A : Set (SFAtom I)) (x : I → ℝ) (d : ℝ) :=
  ∃ a ∈ A, sfOn a x ∧ sfValue a x ≤ d

def sfSlice (a : SFAtom (I × J)) (y : J → ℝ) : SFAtom I :=
  ⟨saContract a.p y, saContract a.q y, (fun g => saContract g y) '' a.guards⟩

theorem sf_slice_on (a : SFAtom (I × J)) (x : I → ℝ) (y : J → ℝ) :
    sfOn (sfSlice a y) x ↔ sfOn a (saOuter x y) := by
  simp [sfOn,sfSlice,sa_tensor]

theorem sf_slice_cost (a : SFAtom (I × J)) (x : I → ℝ) (y : J → ℝ) :
    sfValue (sfSlice a y) x = sfValue a (saOuter x y) := by
  simp [sfValue,sfSlice,sa_tensor]

def sfHide (A : Set (SFAtom (I × J))) (g : Y → J → ℝ) : Set (SFAtom I) :=
  {b | ∃ a ∈ A, ∃ u, b = sfSlice a (g u)}

theorem sf_hidden (A : Set (SFAtom (I × J))) (g : Y → J → ℝ) (x : I → ℝ) (d : ℝ) :
    sfQuery (sfHide A g) x d ↔ ∃ u, sfQuery A (saOuter x (g u)) d := by
  constructor
  · rintro ⟨b,⟨a,ha,u,rfl⟩,ho,hv⟩
    exact ⟨u,a,ha,(sf_slice_on _ _ _).mp ho,by rwa [sf_slice_cost] at hv⟩
  · rintro ⟨u,a,ha,ho,hv⟩
    exact ⟨_,⟨a,ha,u,rfl⟩,(sf_slice_on _ _ _).mpr ho,by rwa [sf_slice_cost]⟩

variable (mul : (I → ℝ) → (I → ℝ) → (K → ℝ)) (inc : (I → ℝ) → (K → ℝ))

def sfPlus (a b : SFAtom I) : SFAtom K :=
  ⟨mul a.p b.q + mul a.q b.p, mul a.q b.q,
    inc '' (insert a.q (insert b.q (a.guards ∪ b.guards)))⟩

variable (x : I → ℝ) (z : K → ℝ)
    (hm : ∀ f g, saEval (mul f g) z = saEval f x * saEval g x)
    (hi : ∀ f, saEval (inc f) z = saEval f x)

include hm hi in
theorem sf_plus_on (a b : SFAtom I) :
    sfOn (sfPlus mul inc a b) z ↔ sfOn a x ∧ sfOn b x := by
  simp only [sfOn,sfPlus,hm,Set.forall_mem_image,hi,Set.forall_mem_insert,Set.mem_union]
  aesop (add safe apply mul_pos)

include hm in
theorem sf_plus_cost {a b : SFAtom I} (ha : sfOn a x) (hb : sfOn b x) :
    sfValue (sfPlus mul inc a b) z = sfValue a x + sfValue b x := by
  unfold sfValue sfPlus
  simp only [sa_add,hm]
  have h1 := ha.1.ne'
  have h2 := hb.1.ne'
  field_simp


def sfJoin (A B : Set (SFAtom I)) : Set (SFAtom K) :=
  {c | ∃ a ∈ A, ∃ b ∈ B, c = sfPlus mul inc a b}

include hm hi in
theorem sf_merge (A B : Set (SFAtom I)) (d : ℝ) :
    sfQuery (sfJoin mul inc A B) z d ↔
    ∃ u v, sfQuery A x u ∧ sfQuery B x v ∧ u+v ≤ d := by
  constructor
  · rintro ⟨c,⟨a,ha,b,hb,rfl⟩,ho,hv⟩
    obtain ⟨ao,bo⟩ := (sf_plus_on mul inc x z hm hi a b).mp ho
    rw [sf_plus_cost mul inc x z hm ao bo] at hv
    exact ⟨_,_,⟨a,ha,ao,le_rfl⟩,⟨b,hb,bo,le_rfl⟩,hv⟩
  · rintro ⟨u,v,⟨a,ha,ao,au⟩,⟨b,hb,bo,bv⟩,h⟩
    refine ⟨_,⟨a,ha,b,hb,rfl⟩,(sf_plus_on mul inc x z hm hi a b).mpr ⟨ao,bo⟩,?_⟩
    rw [sf_plus_cost mul inc x z hm ao bo]
    exact (add_le_add au bv).trans h

end ObsGeom
