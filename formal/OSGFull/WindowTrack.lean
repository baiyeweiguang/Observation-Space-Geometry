import OSGFull.WindowPiece
import OSGFull.WindowProjection
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I E : Type}

structure Data (I : Type) where
  B : ℝ
  μ : ℝ
  ρ : ℝ
  P : I → V3
  C : I → Cam
  baseline : 0 < B
  positive : 0 < μ
  contract : μ < 1
  radius : 0 ≤ ρ
  safe : ρ < 1
  visible : ∀ i, 0 < atCam (C i) (P i) 2

structure Strip (D : Data I) (E : Type) where
  k : ℕ
  slot : Fin (k+1) → I
  edge : Fin k → E
  σ : Steps k
  α : Fin k → ℝ
  γ : Fin k → ℝ
  q : Fin k → ℝ
  r : Fin k → ℝ
  hα : ∀ i, 0 ≤ α i
  hγ : ∀ i, 0 ≤ γ i
  hq : ∀ i, 0 < q i
  hr : ∀ i, 0 < r i
  shared : ∀ i : Fin k, D.P (slot i.castSucc) = D.P (slot i.succ)

variable {D : Data I}
def source (m : Strip D E) (i : Fin m.k) := m.slot i.castSucc
def target (m : Strip D E) (i : Fin m.k) := m.slot i.succ
def left (m : Strip D E) (i : Fin m.k) :=
  matrix D.B (D.C (source m i)) (D.P (source m i)) (-m.σ i) ((1-D.μ)*m.α i) D.ρ (m.q i)
def right (m : Strip D E) (i : Fin m.k) :=
  matrix D.B (D.C (target m i)) (D.P (target m i)) (m.σ i) ((1-D.μ)*m.γ i) D.ρ (m.r i)
def rigidPart (m : Strip D E) (ω u : E → V3) (i : Fin m.k) :=
  -(D.P (source m i) ⨯₃ ω (m.edge i)) + u (m.edge i)
def advance (m : Strip D E) (ω u : E → V3) (p : V3) : Views m.k :=
  Fin.induction p (fun i z => z + rigidPart m ω u i)
def turns (m : Strip D E) (ω : E → V3) : Steps m.k := fun i => ω (m.edge i)
def valid (m : Strip D E) (x : I → V3) (ω u : E → V3) :=
  ∀ i, D.P (target m i)+x (target m i) = rigidStep (D.P (source m i))
    (x (source m i)) (ω (m.edge i)) (u (m.edge i))

theorem actual (m : Strip D E) (x : I → V3) (ω u : E → V3) (hv : valid m x ω u)
    (i : Fin m.k) :
    x (target m i)-x (source m i) =
    rigidPart m ω u i + turns m ω i ⨯₃ av (x ∘ m.slot) i := by
  have hh := hv i
  rw [show D.P (target m i) = D.P (source m i) from (m.shared i).symm] at hh
  exact cayley_edge _ _ _ _ _ hh

structure Bounds (m : Strip D E) (b s θ : ℝ) where
  hb : 0 ≤ b
  hs : 0 ≤ s
  ht : 0 ≤ θ
  hk : (m.k:ℝ)*θ < 1
  hm : ∀ i, len (m.σ i) ≤ s
  hA : ∀ i, fro (left m i) ≤ b/2
  hD : ∀ i, fro (right m i) ≤ b/2

theorem propagated (m : Strip D E) (x : I → V3) (ω u : E → V3) (hv : valid m x ω u)
    (b s θ : ℝ) (H : Bounds m b s θ) (ha : ∀ e, len (ω e) ≤ θ) :
    test (left m) (right m) m.σ (turns m ω) (advance m ω u (x (m.slot 0))) b s θ ≤
      model (left m) (right m) m.σ (turns m ω) (x ∘ m.slot) := by
  refine piece _ _ _ _ _ _ _ _ _ H.hb H.hs H.ht H.hk (fun i => ha _) H.hm H.hA H.hD ?_ ?_
  · simp [advance]
  · intro i
    have he := actual m x ω u hv i
    simp only [Pi.sub_apply,Function.comp_apply,advance,Fin.induction_succ]
    unfold target source at he
    linear_combination (norm := module) he
end OSG.Window
