import OSGFull.MixedBoundEnvelope
import OSGFull.MixedBoundSampling
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

theorem upper (K : X × Y → ℝ) (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ)
    (S : Set X) (T : Set Y) (Z : Set (Coord r)) (hs : IsCompact S)
    (ht : IsCompact T) (hz : IsCompact Z) (hn : Z.Nonempty) (hc : Convex ℝ Z)
    (hu : ∀ p ∈ S ×ˢ Z, ContDiffAt ℝ 2 U p) (hv : ∀ p ∈ Z ×ˢ T, ContDiffAt ℝ 2 V p)
    (hma : ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ Z, K (x,y) ≤ U (x,z) + V (z,y))
    (hmi : ∀ x ∈ S, ∀ y ∈ T, ∃ z ∈ interior Z, K (x,y) = U (x,z) + V (z,y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (m : ℕ) (g : S → T → ℝ),
      m ≤ C * (Real.sqrt ε)⁻¹ ^ r ∧ Nonempty (CutRank.Split g (Fin m)) ∧
      ∀ (x : S) (y : T), K (x,y) ≤ g x y ∧ g x y ≤ K (x,y) + ε := by
  obtain ⟨L,hL,hquad⟩ := envelope K U V S T Z hs ht hz hc hu hv hma hmi
  obtain ⟨C,hC,hnet⟩ := net Z hz hn L hL
  refine ⟨C,hC,?_⟩
  intro ε hε he
  obtain ⟨m,p,hm,hp⟩ := hnet ε hε he
  obtain ⟨i,_⟩ := hp hn.some hn.some_mem
  let f := fun (i : Fin m) (x : S) => U (x,p i)
  let g := fun (i : Fin m) (y : T) => V (p i,y)
  have hhi : ∀ (x : S) (y : T), ∃ j, f j x + g j y ≤ K (x,y) + ε := by
    intro x y
    obtain ⟨z,hmz,hz'⟩ := hquad x x.property y y.property
    obtain ⟨j,hj⟩ := hp z hmz
    exact ⟨j,(hz' (p j) (p j).property).trans (add_le_add_right hj _)⟩
  obtain ⟨H,hd,hH⟩ := sample (fun (x : S) (y : T) => K (x,y)) m f g ε ⟨i⟩
    (fun x y j => hma x x.property y y.property (p j) (p j).property) hhi
  exact ⟨m,H,hm,hd,hH⟩

end OSG.MixedBound
