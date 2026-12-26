import OSGFull.MixedBoundRepresentation
import OSGFull.MixedBoundLower
import OSGFull.MixedBoundUpper
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


def feasible (K : X × Y → ℝ) (S : Set X) (T : Set Y) (ε : ℝ) (majorant : Bool) : Set ℕ :=
  {m | ∃ g : S → T → ℝ, Nonempty (CutRank.Split g (Fin m)) ∧
    (∀ x y, |g x y - K (x,y)| ≤ ε) ∧
    (majorant = true → ∀ (x : S) (y : T), K (x,y) ≤ g x y)}

def Counts (K : X × Y → ℝ) (r : ℕ) (S : Set X) (T : Set Y) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ majorant : Bool,
    ∃ m : ℕ, IsLeast (feasible K S T ε majorant) m ∧
      c * (Real.sqrt ε)⁻¹ ^ r ≤ m ∧ m ≤ C * (Real.sqrt ε)⁻¹ ^ r

theorem exact_of_zero (K : X × Y → ℝ) (a : X × Y)
    (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r)
    (S : Set X) (T : Set Y) (Z : Set (Coord r)) (ha : a.1 ∈ S) (hb : a.2 ∈ T)
    (h : Representation K a U V z S T Z) (hr : r = 0) :
    ∀ majorant, IsLeast (feasible K S T 0 majorant) 1 := by
  subst r
  intro majorant
  have he (x : S) (y : T) : K (x,y) = U (x,0) + V (0,y) := by
    have hz : z (x,y) = 0 := funext fun i => Fin.elim0 i
    simpa only [hz] using (h.opt x x.property y y.property).2
  constructor
  · refine ⟨fun x y => K (x,y),
      ⟨⟨fun _ x => U (x,0),fun _ y => V (0,y),fun _ x y => (he x y).le,
        fun x y => ⟨0,he x y⟩⟩⟩,?_,?_⟩
    · simp
    · exact fun _ _ _ => le_rfl
  · rintro m ⟨g,⟨D⟩,_,_⟩
    obtain ⟨i,_⟩ := D.hit ⟨a.1,ha⟩ ⟨a.2,hb⟩
    exact i.pos

theorem counts_of_representation [FiniteDimensional ℝ Y] (K : X × Y → ℝ) (a : X × Y)
    (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r)
    (S : Set X) (T : Set Y) (Z : Set (Coord r))
    (hs : IsCompact S) (ht : IsCompact T) (hz : IsCompact Z) (hn : Z.Nonempty) (hc : Convex ℝ Z)
    (ha : S ∈ 𝓝 a.1) (hb : T ∈ 𝓝 a.2) (hk : Smooth K a) (hr : r ≤ order K a)
    (h : Representation K a U V z S T Z) : Counts K r S T := by
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨c,hc',hl⟩ := lower K a.1 a.2 (hk.atPoint.of_le hle) hr S T ha hb
  have hm : ∀ x ∈ S, ∀ y ∈ T, ∃ w ∈ interior Z, K (x,y) = U (x,w) + V (w,y) :=
    fun x hx y hy => ⟨z (x,y),h.opt x hx y hy⟩
  obtain ⟨C,hC,hu⟩ := upper K U V S T Z hs ht hz hn hc
    (fun p hp => (h.left p hp).of_le hle) (fun p hp => (h.right p hp).of_le hle)
    h.majorizes hm
  refine ⟨c,C,hc',hC,?_⟩
  intro ε hε hε' majorant
  obtain ⟨m,g,hcount,hg,hg'⟩ := hu ε hε hε'
  have hmem : m ∈ feasible K S T ε majorant := by
    refine ⟨g,hg,?_,fun _ x y => (hg' x y).1⟩
    intro x y
    rw [abs_of_nonneg (sub_nonneg.mpr (hg' x y).1)]
    linarith [(hg' x y).2]
  let n := sInf (feasible K S T ε majorant)
  have hleast : IsLeast (feasible K S T ε majorant) n :=
    ⟨Nat.sInf_mem ⟨m,hmem⟩,fun _ h' => Nat.sInf_le h'⟩
  obtain ⟨G,⟨D⟩,H,_⟩ := hleast.1
  exact ⟨n,hleast,hl ε hε n G D H,(Nat.cast_le.mpr (hleast.2 hmem)).trans hcount⟩

end OSG.Normal
