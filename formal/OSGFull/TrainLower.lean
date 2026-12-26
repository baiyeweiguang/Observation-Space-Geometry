import OSGFull.TrainBridge
import OSGFull.MixedBoundLower
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


theorem reindex {A B J' : Type} {f : A → B → ℝ} (d : CutRank.Split f J) (e : J ≃ J') :
    Nonempty (CutRank.Split f J') := by
  refine ⟨⟨fun i => d.left (e.symm i),fun i => d.right (e.symm i),
    fun i x y => d.upper (e.symm i) x y,?_⟩⟩
  intro x y
  obtain ⟨i,hi⟩ := d.hit x y
  exact ⟨e i,by simpa using hi⟩

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [FiniteDimensional ℝ B] {r : ℕ}

theorem cut_lower (K : Pose I → ℝ) (S : Boxes I) (s : Finset I)
    (U : Set A) (V : Set B) (w : A → B → Pose I)
    (hw : Assembly S s (fun (x : U) (y : V) => w x y))
    (a : A) (b : B) (ha : U ∈ 𝓝 a) (hb : V ∈ 𝓝 b)
    (hk : ContDiffAt ℝ 2 (fun p : A × B => K (w p.1 p.2)) (a,b))
    (hr : r ≤ order (fun p : A × B => K (w p.1 p.2)) (a,b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (J : Type) [Fintype J],
      Cut K S s J ε ε → c * (Real.sqrt ε)⁻¹ ^ r ≤ (Fintype.card J : ℝ) := by
  obtain ⟨c,hc,h⟩ := lower _ a b hk hr U V ha hb
  refine ⟨c,hc,?_⟩
  intro ε hε J _ hcut
  obtain ⟨g,⟨d⟩,hg⟩ := hcut _ _ _ hw
  obtain ⟨d'⟩ := reindex d (Fintype.equivFin J)
  apply h ε hε _ g d'
  intro x y
  have he := hg x y
  dsimp only at he ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem model_lower (K : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I)
    (U : Set A) (V : Set B) (w : A → B → Pose I)
    (hw : Assembly S (initial e (k/2)) (fun (x : U) (y : V) => w x y))
    (a : A) (b : B) (ha : U ∈ 𝓝 a) (hb : V ∈ 𝓝 b)
    (hk : ContDiffAt ℝ 2 (fun p : A × B => K (w p.1 p.2)) (a,b))
    (hr : r ≤ order (fun p : A × B => K (w p.1 p.2)) (a,b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (J : Type) [Fintype J] [Nonempty J],
      Model K S e J ε ε → c * (Real.sqrt ε)⁻¹ ^ r ≤ (Fintype.card J : ℝ) := by
  obtain ⟨c,hc,h⟩ := cut_lower K S _ U V w hw a b ha hb hk hr
  exact ⟨c,hc,fun ε hε J _ _ hm => h ε hε J (hm.cut (k/2) (by omega))⟩

end OSG.Train
