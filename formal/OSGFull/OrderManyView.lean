import OSGFull.OrderManyBasic
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose Fn firstR basis_mem)
noncomputable section
namespace OSG.OrderMany
variable {u v : Pose → V3}

theorem V1.const (w : V3) : V1 (fun _ => w) := fun _ => A1.const _

theorem V1.add (hu : V1 u) (hv : V1 v) : V1 (fun z => u z + v z) :=
  fun i => (hu i).add (hv i)

theorem V1.sub (hu : V1 u) (hv : V1 v) : V1 (fun z => u z - v z) :=
  fun i => (hu i).sub (hv i)

theorem V1.scale (a : ℝ) (hu : V1 u) : V1 (fun z => a • u z) :=
  fun i => (hu i).scale a

theorem V1.smul {f : Fn} (hu : V1 u) (hf : A1 f) (h : Fixed f ∨ Fixed u) :
    V1 (fun z => f z • u z) :=
  fun i => hf.mixed (hu i) (h.imp_right fun hx => hx.map (fun t => t i))

theorem V1.norm (hu : V1 u) : A2 (fun z => norm2 (u z)) :=
  A2.sum (fun i z => u z i * u z i) fun i => (hu i).mul (hu i)

theorem V1.dot (hu : V1 u) (hv : V1 v) (h : Fixed u ∨ Fixed v) :
    A1 (fun z => u z ⬝ᵥ v z) := by
  refine A1.sum (fun i z => u z i * v z i) fun i => (hu i).mixed (hv i) ?_
  exact h.imp (fun hx => hx.map (fun x => x i)) (fun hx => hx.map (fun x => x i))

theorem V1.cross (hu : V1 u) (hv : V1 v) (h : Fixed u ∨ Fixed v) :
    V1 (fun z => crossProduct (u z) (v z)) := by
  have hp (i j) : A1 (fun z => u z i * v z j) :=
    (hu i).mixed (hv j) (h.imp (fun hx => hx.map (fun x => x i)) (fun hx => hx.map (fun x => x j)))
  intro i
  fin_cases i
  · exact (hp 1 2).sub (hp 2 1)
  · exact (hp 2 0).sub (hp 0 2)
  · exact (hp 0 1).sub (hp 1 0)

variable {ι : Type} [DecidableEq ι]

def vary (a : ι → View) (k : ι) (z : Pose) (i : ι) : View :=
  { a i with U := if k = i then z.R else (a i).U
             rot := by split; exact z.so; exact (a i).rot }

def n (a : ι → View) (k i : ι) (z : Pose) := axis (vary a k z i)
def beam (a : ι → View) (k i : ι) (z : Pose) :=
  (vary a k z i).U *ᵥ ray (a i)
def p (a : ι → View) (k i : ι) (z : Pose) := point (vary a k z i)
def b (a : ι → View) (k i : ι) (z : Pose) := rhs (vary a k z i)

variable (a : ι → View) (k : ι) {i j : ι}

theorem unrelated (h : k ≠ i) : Fixed (fun z => vary a k z i) :=
  ⟨a i, fun z => by simp [vary,h]⟩

theorem fixed_n (h : k ≠ i) : Fixed (n a k i) := (unrelated a k h).map axis
theorem fixed_b (h : k ≠ i) : Fixed (b a k i) := (unrelated a k h).map rhs
theorem fixed_p (h : k ≠ i) : Fixed (p a k i) := (unrelated a k h).map point
theorem fixed_beam (h : k ≠ i) : Fixed (beam a k i) :=
  (unrelated a k h).map (fun v => v.U *ᵥ ray v)

theorem apart (h : i ≠ j) : Fixed (n a k i) ∨ Fixed (n a k j) := by
  by_cases hi : k = i
  · exact .inr (fixed_n a k (hi ▸ h))
  · exact .inl (fixed_n a k hi)

theorem entry (i : ι) (s t : Fin 3) : A1 (fun z => (vary a k z i).U s t) := by
  by_cases h : k = i
  · simp only [vary,if_pos h]
    exact basis_mem firstR (some (s,t))
  · simp only [vary,if_neg h]
    exact A1.const _

theorem mul_vec (i : ι) (x : V3) : V1 (fun z => (vary a k z i).U *ᵥ x) := by
  intro s
  refine A1.sum (fun t z => (vary a k z i).U s t * x t) fun t => ?_
  exact (entry a k i s t).mixed (A1.const _) (.inr ⟨_,fun _ => rfl⟩)

theorem linear_n (i : ι) : V1 (n a k i) := fun s => entry a k i s 2
theorem linear_beam (i : ι) : V1 (beam a k i) := mul_vec a k i (ray (a i))
theorem linear_p (i : ι) : V1 (p a k i) :=
  (V1.const (a i).C).add ((linear_beam a k i).scale (a i).z)
theorem linear_b (i : ι) : A1 (b a k i) :=
  (A1.const (a i).z).add ((linear_n a k i).dot (V1.const (a i).C) (.inr ⟨_,fun _ => rfl⟩))

theorem linear_cross (h : i ≠ j) :
    V1 (fun z => crossProduct (n a k i z) (n a k j z)) :=
  (linear_n a k i).cross (linear_n a k j) (apart a k h)

theorem fixed_cross (hi : k ≠ i) (hj : k ≠ j) :
    Fixed (fun z => crossProduct (n a k i z) (n a k j z)) :=
  (fixed_n a k hi).both (fixed_n a k hj) (fun u v => crossProduct u v)

end OSG.OrderMany
