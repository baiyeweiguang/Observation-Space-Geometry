import OSGFull.TrainGrowth
import OSGFull.MixedBoundEnvelope
import OSGFull.MixedBoundSampling
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

variable [Fintype I] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [Fintype I] in
theorem box_compact {S : Boxes I} (h : Windows S) : IsCompact (box S) :=
  isCompact_pi_infinite h.compact

omit [Fintype I] in
theorem box_convex {S : Boxes I} (h : Windows S) : Convex ℝ (box S) := by
  intro x hx y hy a b ha hb hab i
  exact h.convex i (hx i) (hy i) ha hb hab

omit [Fintype I] in
theorem box_nonempty {S : Boxes I} (h : Windows S) : (box S).Nonempty :=
  ⟨fun i => (h.nonempty i).some,fun i => (h.nonempty i).some_mem⟩

structure Latent (K : Pose I → ℝ) (S : Boxes I) (W : Set Z)
    (L : I → Camera × Z → ℝ) : Prop where
  compact : IsCompact W
  convex : Convex ℝ W
  nonempty : W.Nonempty
  smooth : ∀ i, ∀ p ∈ S i ×ˢ W, ContDiffAt ℝ 2 (L i) p
  major : ∀ x ∈ box S, ∀ w ∈ W, K x ≤ ∑ i, L i (x i,w)
  exactMin : ∀ x ∈ box S, ∃ w ∈ interior W, K x = ∑ i, L i (x i,w)

variable {S : Boxes I} {K : Pose I → ℝ} {W : Set Z} {L : I → Camera × Z → ℝ}

theorem Latent.change (h : Latent K S W L) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Z ≃L[ℝ] Y) : Latent K S (e '' W) (fun i p => L i (p.1,e.symm p.2)) := by
  refine ⟨h.compact.image e.continuous,h.convex.linear_image e.toLinearEquiv.toLinearMap,
    h.nonempty.image e,?_,?_,?_⟩
  · rintro i ⟨u,v⟩ ⟨hu,z,hz,rfl⟩
    have hm : e.symm (e z) ∈ W := by simpa
    exact (h.smooth i (u,e.symm (e z)) ⟨hu,hm⟩).comp
      (f := fun p : Camera × Y => (p.1,e.symm p.2)) (u,e z) (by fun_prop)
  · rintro x hx _ ⟨w,hw,rfl⟩
    simpa using h.major x hx w hw
  · intro x hx
    obtain ⟨z,hz,he⟩ := h.exactMin x hx
    have hm : e z ∈ interior (e '' W) := by
      change e.toHomeomorph z ∈ interior (e.toHomeomorph '' W)
      rw [← Homeomorph.image_interior]
      exact ⟨z,hz,rfl⟩
    exact ⟨e z,hm,by simpa using he⟩

theorem Latent.sample {r : ℕ} {W : Set (Coord r)} {L : I → Camera × Coord r → ℝ}
    (h : Latent K S W L) (hs : Windows S) :
    Growth (fun J ε => ∃ f : I → J → Camera → ℝ, Shared K S f ε) r := by
  let F := fun p : Pose I × Coord r => ∑ i, L i (p.1 i,p.2)
  have hh : ∀ p ∈ box S ×ˢ W, ContDiffAt ℝ 2 F p := by
    intro p hp
    apply ContDiffAt.sum
    intro i _
    exact (h.smooth i (p.1 i,p.2) ⟨hp.1 i,hp.2⟩).comp
      (f := fun p : Pose I × Coord r => (p.1 i,p.2)) p (by fun_prop)
  obtain ⟨B,hB,hb⟩ := hessian_bound F _ ((box_compact hs).prod h.compact) hh
  obtain ⟨C,hC,hnet⟩ := net W h.compact h.nonempty B hB
  refine ⟨C,hC,?_⟩
  intro ε hε he
  obtain ⟨m,p,hm,hp⟩ := hnet ε hε he
  obtain ⟨j,_⟩ := hp h.nonempty.some h.nonempty.some_mem
  let f := fun (i : I) (j : Fin m) (x : Camera) => L i (x,p j)
  refine ⟨m,j.pos,hm,f,?_,?_⟩
  · intro i n x hx
    exact ((h.smooth i (x,p n) ⟨hx,(p n).property⟩).continuousAt.comp
      (f := fun u : Camera => (u,(p n).val)) (by fun_prop)).continuousWithinAt
  · intro x hx
    refine ⟨fun n => h.major x hx (p n) (p n).property,?_⟩
    obtain ⟨z,hz,heq⟩ := h.exactMin x hx
    obtain ⟨i,hi⟩ := hp z (interior_subset hz)
    have hlo : ∀ w ∈ W, F (x,z) ≤ F (x,w) := fun w hw => heq.ge.trans (h.major x hx w hw)
    have hh' := point_error F (box S) W h.convex B hB hh hb x hx z hz hlo (p i) (p i).property
    exact ⟨i,hh'.trans (add_le_add heq.ge hi)⟩

theorem Latent.shared [FiniteDimensional ℝ Z] (h : Latent K S W L) (hs : Windows S) :
    Growth (fun J ε => ∃ f : I → J → Camera → ℝ, Shared K S f ε) (Module.finrank ℝ Z) :=
  (h.change (Module.finBasis ℝ Z).equivFun.toContinuousLinearEquiv).sample hs

end OSG.Train
