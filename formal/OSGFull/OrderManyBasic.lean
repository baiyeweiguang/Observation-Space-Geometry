import OSGFull.ManySupport
import OSGFull.Harmonics
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose Fn firstR rot kr harmonic roFeat space basis_mem harmonic_mem skew_mem)
noncomputable section
namespace OSG.OrderMany

/-- The translation in Pose never enters either space.  The rotation ranges over SO(3). -/
def A1 (f : Fn) : Prop := f ∈ space firstR
def A2 (f : Fn) : Prop := f ∈ space roFeat
def V1 (f : Pose → V3) : Prop := ∀ i, A1 (fun z => f z i)
def Fixed {α : Type} (f : Pose → α) : Prop := ∃ c, ∀ z, f z = c

theorem basis_product (i j : Option (Fin 3 × Fin 3)) : firstR i * firstR j ∈ space roFeat := by
  rcases i with _ | ⟨i,a⟩ <;> rcases j with _ | ⟨j,b⟩
  · rw [show firstR none = 1 from rfl,one_mul]
    exact basis_mem roFeat (.inl ())
  · rw [show firstR none = 1 from rfl,one_mul]
    exact basis_mem roFeat (.inr (.inl (j,b)))
  · rw [show firstR none = 1 from rfl,mul_one]
    exact basis_mem roFeat (.inr (.inl (i,a)))
  have he : firstR (some (i,a)) * firstR (some (j,b)) =
      harmonic i j a b + (kr i j * kr a b / 3) • roFeat (.inl ()) +
      (1/2 : ℝ) • (rot i a * rot j b - rot i b * rot j a) := by
    funext z
    change z.R i a * z.R j b = harmonic i j a b z + kr i j * kr a b / 3 * 1 +
      1/2*(z.R i a*z.R j b-z.R i b*z.R j a)
    unfold harmonic
    ring
  rw [he]
  exact (space roFeat).add_mem ((space roFeat).add_mem (harmonic_mem i j a b)
    ((space roFeat).smul_mem _ (basis_mem roFeat _))) ((space roFeat).smul_mem _ (skew_mem i j a b))

variable {f g h : Fn} {α β γ : Type}

theorem Fixed.map {u : Pose → α} (hu : Fixed u) (p : α → β) : Fixed (fun z => p (u z)) := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨p a, fun z => congrArg p (ha z)⟩

theorem Fixed.both {u : Pose → α} {v : Pose → β} (hu : Fixed u) (hv : Fixed v)
    (p : α → β → γ) : Fixed (fun z => p (u z) (v z)) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨p a b,fun z => congrArg₂ p (ha z) (hb z)⟩

theorem A1.const (a : ℝ) : A1 (fun _ => a) := by
  have he : (fun _ : Pose => a) = a • firstR none := by
    funext z
    change a = a * 1
    exact (mul_one a).symm
  rw [he]
  exact (space firstR).smul_mem _ (basis_mem firstR _)

theorem Fixed.linear (hf : Fixed f) : A1 f := by
  obtain ⟨a,ha⟩ := hf
  rw [show f = fun _ => a from funext ha]
  exact A1.const a

theorem A1.mul (hf : A1 f) (hg : A1 g) : A2 (fun z => f z * g z) :=
  Harmonics.bilinear firstR firstR (space roFeat) basis_product hf hg

theorem A1.sq (hf : A1 f) : A2 (fun z => (f z)^2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem A2.const (a : ℝ) : A2 (fun _ => a) := by
  simpa using (A1.const a).mul (A1.const 1)

theorem A1.add (hf : A1 f) (hg : A1 g) : A1 (fun z => f z + g z) :=
  (space firstR).add_mem hf hg

theorem A2.add (hf : A2 f) (hg : A2 g) : A2 (fun z => f z + g z) :=
  (space roFeat).add_mem hf hg

theorem A1.sub (hf : A1 f) (hg : A1 g) : A1 (fun z => f z - g z) :=
  (space firstR).sub_mem hf hg

theorem A2.sub (hf : A2 f) (hg : A2 g) : A2 (fun z => f z - g z) :=
  (space roFeat).sub_mem hf hg

theorem A1.scale (a : ℝ) (hf : A1 f) : A1 (fun z => a*f z) :=
  (space firstR).smul_mem a hf

theorem A2.scale (a : ℝ) (hf : A2 f) : A2 (fun z => a*f z) :=
  (space roFeat).smul_mem a hf

theorem A1.sum {ι : Type} [Fintype ι] (p : ι → Fn) (hp : ∀ i, A1 (p i)) :
    A1 (fun z => ∑ i, p i z) := by
  have he : (fun z => ∑ i, p i z) = ∑ i, p i := by ext; simp
  rw [he]
  exact (space firstR).sum_mem fun i _ => hp i

theorem A2.sum {ι : Type} [Fintype ι] (p : ι → Fn) (hp : ∀ i, A2 (p i)) :
    A2 (fun z => ∑ i, p i z) := by
  have he : (fun z => ∑ i, p i z) = ∑ i, p i := by ext; simp
  rw [he]
  exact (space roFeat).sum_mem fun i _ => hp i

theorem A1.mixed (hf : A1 f) (hg : A1 g) (h : Fixed f ∨ Fixed g) :
    A1 (fun z => f z * g z) := by
  rcases h with ⟨a,ha⟩ | ⟨b,hb⟩
  · simp only [ha]; exact hg.scale a
  · simp only [hb,mul_comm _ b]; exact hf.scale b

theorem A1.triple (hf : A1 f) (hg : A1 g) (hh : A1 h)
    (he : Fixed f ∨ Fixed g ∨ Fixed h) : A2 (fun z => f z * g z * h z) := by
  rcases he with h1 | h2 | h3
  · exact (hf.mixed hg (.inl h1)).mul hh
  · exact (hf.mixed hg (.inr h2)).mul hh
  · simp only [mul_assoc]
    exact hf.mul (hg.mixed hh (.inr h3))

end OSG.OrderMany
