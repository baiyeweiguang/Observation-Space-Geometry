import OSGFull.TrainLaw
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

open OSG.RefRank (Params basisVector cutMatrix second)
variable [Fintype I] [DecidableEq I]


def Complete (F : Pose I → ℝ) (S : Boxes I) (N : ℕ) : Prop :=
  (∀ A : RefRank.Cut I, Law (Cut F S A.1) (min (3*N) (6 * small A.1))) ∧
  ∀ k, ∀ e : Fin k ≃ I, Law (Model F S e) (min (3*N) (6 * (k/2)))

theorem complete {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {W : Set Z} {L : I → Camera × Z → ℝ}
    (F : Pose I → ℝ) (S : Boxes I) (N : ℕ) (hk : 3 ≤ Fintype.card I)
    (hs : Windows S) (h0 : box S ∈ 𝓝 0) (hF : ∀ x ∈ box S, ContDiffAt ℝ 2 F x)
    (hl : Latent F S W L) (hd : Module.finrank ℝ Z = 3*N) (hr : Witnesses F N) :
    Complete F S N := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hcut,horder⟩ := upper F S hs hF hl
  rw [hd] at hcut horder
  have hlower := hr.lower S h0 hF
  constructor
  · intro A
    exact from_bounds _ _ (fun _ _ _ _ h h' => Cut.relax h' h) (hlower A) (hcut A.1)
  · intro k e
    have he : Fintype.card I = k := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
    apply from_bounds (Model F S e) _ (fun _ _ _ _ h h' => Model.relax h' h)
      (middle_lower hlower e (by omega))
    obtain ⟨C,hC,hm⟩ := horder k (by omega)
    refine ⟨C,hC,?_⟩
    intro ε hε he'
    obtain ⟨m,hm,hcount,hall⟩ := hm ε hε he'
    exact ⟨m,hm,hcount,hall e⟩

end OSG.Train
