import OSGFull.CycleRows
import OSGFull.CycleAffine
open Matrix ObsGeom
noncomputable section
namespace OSG.Cycle

variable {I J E R : Type} [Fintype E] [Fintype R]
variable (camera : E → I) (point : E → J) (B : Matrix R E ℝ)

def consistent (s : Slice I E) :=
  (Minors.append (rows camera B s) (rhs camera B s)).rank = (rows camera B s).rank

theorem compatible (h : CycleBasis camera point B) (s : Slice I E) :
    consistent camera B s ↔ ∃ u, realizes camera point s u := by
  rw [consistent,rank_test]
  exact exists_congr (physical camera point B s h)

abbrev Active := {s : Slice I E // consistent camera B s}

def size (s : Active camera B) := (rows camera B s.val).rank
def pick (s : Active camera B) : Fin (size camera B s) → R × Fin 3 :=
  (choose_rows (rows camera B s.val)).choose
def reduced (s : Active camera B) : Matrix (Fin (size camera B s)) (E ⊕ E) ℝ :=
  selected (rows camera B s.val) (pick camera B s)
def target (s : Active camera B) : Fin (size camera B s) → ℝ :=
  rhs camera B s.val ∘ pick camera B s

theorem independent (s : Active camera B) :
    basis (rows camera B s.val) (pick camera B s) :=
  (choose_rows (rows camera B s.val)).choose_spec

theorem gram [DecidableEq E] (s : Active camera B) :
    0 < (reduced camera B s * (reduced camera B s)ᵀ).det := by
  have h := independent camera B s
  exact gram_pos _ (h.2.1.trans h.2.2)

theorem fixed_slice (h : CycleBasis camera point B) (s : Active camera B) (u : Pixels E) :
    realizes camera point s.val u ↔ reduced camera B s *ᵥ u = target camera B s := by
  rw [← physical camera point B s.val h]
  exact recover _ _ _ (independent camera B s) s.property u

theorem union (h : CycleBasis camera point B) (u : Pixels E) :
    calibratedImage camera point (fun e => u (.inl e)) (fun e => u (.inr e)) ↔
    ∃ s : Active camera B, reduced camera B s *ᵥ u = target camera B s := by
  rw [physical_union]
  constructor
  · rintro ⟨s,hs⟩
    let a : Active camera B := ⟨s,(compatible camera point B h s).mpr ⟨u,hs⟩⟩
    exact ⟨a,(fixed_slice camera point B h a u).mp hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨s.val,(fixed_slice camera point B h s u).mpr hs⟩

variable [DecidableEq E]

def value (y : Pixels E) (s : Active camera B) : ℝ :=
  Minors.quotient (reduced camera B s) (reduced camera B s *ᵥ y - target camera B s)

theorem minimum (h : CycleBasis camera point B) (y : Pixels E) (s : Active camera B) :
    IsLeast {d : ℝ | ∃ u, realizes camera point s.val u ∧ d = (y-u) ⬝ᵥ (y-u)}
      (value camera B y s) := by
  obtain ⟨_,p,hp,he,hl⟩ := Minors.project _ y (target camera B s) (gram camera B s).ne'
  exact ⟨⟨p,(fixed_slice camera point B h s p).mpr hp,he.symm⟩,by
    rintro _ ⟨u,hu,rfl⟩
    exact hl u ((fixed_slice camera point B h s u).mp hu)⟩

theorem zero (y : Pixels E) (s : Active camera B) (h : size camera B s = 0) :
    value camera B y s = 0 := by
  have aux (k : ℕ) (hk : k = 0) (A : Matrix (Fin k) (E ⊕ E) ℝ) (b : Fin k → ℝ) :
      Minors.quotient A (A *ᵥ y - b) = 0 := by
    subst k
    exact Minors.empty_rows A y b
  exact aux _ h _ _

theorem all_slices (h : CycleBasis camera point B) (y : Pixels E) :
    sInf {d : ℝ | ∃ u : Pixels E,
      calibratedImage camera point (fun e => u (.inl e)) (fun e => u (.inr e)) ∧
      d = (y-u) ⬝ᵥ (y-u)} = sInf (Set.range (value camera B y)) := by
  refine Eq.trans (congrArg sInf ?_) (Minors.all_slices (size camera B) (reduced camera B) y
    (target camera B) (fun s => (gram camera B s).ne'))
  ext d
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨s,hs⟩ := (union camera point B h u).mp hu
    exact ⟨s,u,hs,rfl⟩
  · rintro ⟨s,u,hu,rfl⟩
    exact ⟨u,(union camera point B h u).mpr ⟨s,hu⟩,rfl⟩

end OSG.Cycle
