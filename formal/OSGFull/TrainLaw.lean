import OSGFull.TrainWitness
import OSGFull.TrainUpper
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def counts (P : Type → ℝ → ℝ → Prop) (ε : ℝ) (oneSided : Bool) : Set ℕ :=
  {m | 0 < m ∧ P (Fin m) (if oneSided then 0 else ε) ε}

def Law (P : Type → ℝ → ℝ → Prop) (r : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ oneSided : Bool,
    ∃ m : ℕ, IsLeast (counts P ε oneSided) m ∧ c * (Real.sqrt ε)⁻¹ ^ r ≤ m ∧
      m ≤ C * (Real.sqrt ε)⁻¹ ^ r

theorem from_bounds (P : Type → ℝ → ℝ → Prop) (r : ℕ)
    (hm : ∀ (J : Type) (a b ε : ℝ), a ≤ b → P J a ε → P J b ε)
    (hl : Lower (fun J ε => P J ε ε) r) (hu : Growth (fun J ε => P J 0 ε) r) :
    Law P r := by
  obtain ⟨c,hc,hl⟩ := hl
  obtain ⟨C,hC,hu⟩ := hu
  refine ⟨c,C,hc,hC,?_⟩
  intro ε hε hε' b
  obtain ⟨n,hn,hcount,hp⟩ := hu ε hε hε'
  have hmem : n ∈ counts P ε b := ⟨hn,hm _ _ _ _ (by split <;> positivity) hp⟩
  let m := sInf (counts P ε b)
  have he : IsLeast (counts P ε b) m := ⟨Nat.sInf_mem ⟨n,hmem⟩,fun _ h => Nat.sInf_le h⟩
  have hpos : 0 < m := he.1.1
  letI : NeZero m := ⟨hpos.ne'⟩
  have hlow := hl ε hε (Fin m) (hm _ _ _ _ (by split <;> first | exact hε.le | exact le_rfl)
    he.1.2)
  rw [Fintype.card_fin] at hlow
  exact ⟨m,he,hlow,(Nat.cast_le.mpr (he.2 hmem)).trans hcount⟩

theorem Cut.relax {F : Pose I → ℝ} {S : Boxes I} {s : Finset I} {a b ε : ℝ}
    (h : Cut F S s J a ε) (hab : a ≤ b) : Cut F S s J b ε := by
  intro A B w hw
  obtain ⟨g,hg,he⟩ := h A B w hw
  exact ⟨g,hg,fun x y => ⟨(sub_le_sub_left hab _).trans (he x y).1,(he x y).2⟩⟩

theorem Model.relax {F : Pose I → ℝ} {S : Boxes I} {e : Fin k ≃ I} {a b ε : ℝ}
    (h : Model F S e J a ε) (hab : a ≤ b) : Model F S e J b ε := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x hx => ⟨fun p => (sub_le_sub_left hab _).trans ((hc x hx).1 p),
    (hc x hx).2⟩⟩

variable [Fintype I] [DecidableEq I]

theorem Witnesses.lower {F : Pose I → ℝ} {N : ℕ} (h : Witnesses F N) (S : Boxes I)
    (h0 : box S ∈ 𝓝 0) (hF : ∀ x ∈ box S, ContDiffAt ℝ 2 F x) (A : RefRank.Cut I) :
    Lower (fun J ε => Cut F S A.1 J ε ε) (min (3*N) (6 * small A.1)) := by
  rw [small,← Finset.card_compl,min_comm (3*N)]
  exact lower_of_witness F S h0 hF A _ ((h A).mono fun _ hx => hx.ge)

theorem middle_lower {F : Pose I → ℝ} {S : Boxes I} {N : ℕ}
    (h : ∀ A : RefRank.Cut I, Lower (fun J ε => Cut F S A.1 J ε ε)
      (min (3*N) (6 * small A.1))) (e : Fin k ≃ I) (hk : 2 ≤ k) :
    Lower (fun J ε => Model F S e J ε ε) (min (3*N) (6 * (k/2))) := by
  have he : Fintype.card I = k := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  let s := initial e (k/2)
  have hs : s.card = k/2 := card_initial e _ (by omega)
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hn : sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  have hm : small s = k/2 := by rw [small]; omega
  have hl : Lower (fun J ε => Cut F S s J ε ε) (min (3*N) (6 * small s)) :=
    h ⟨s,hne,hn⟩
  rw [hm] at hl
  obtain ⟨c,hc,hbound⟩ := hl
  refine ⟨c,hc,?_⟩
  intro ε hε J _ _ hmodel
  exact hbound ε hε J (hmodel.cut (k/2) (by omega))

end OSG.Train
