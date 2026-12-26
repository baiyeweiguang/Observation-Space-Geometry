import OSGFull.TrainCoordinates
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

open OSG.RefRank (Params basisVector cutMatrix second)
variable [Fintype I] [DecidableEq I]


def Witnesses (F : Pose I → ℝ) (N : ℕ) : Prop :=
  ∀ A : RefRank.Cut I, ∃ᶠ x in 𝓝 (0:Params I),
    (cutMatrix A (fun y => F (Function.curry y)) x).rank =
      min (6 * min A.1.card A.1ᶜ.card) (3*N)

theorem transfer {F G : Pose I → ℝ} {N : ℕ} (h : Witnesses F N)
    (ht : ∃ slope : Pose I → Pose I, slope 0 = 0 ∧ ContinuousAt slope 0 ∧
      ∀ᶠ x in 𝓝 (0:Pose I), ∀ A : RefRank.Cut I,
      (cutMatrix A (fun y => G (Function.curry y)) (Function.uncurry (slope x))).rank =
      (cutMatrix A (fun y => F (Function.curry y)) (Function.uncurry x)).rank) :
    Witnesses G N := by
  obtain ⟨s,h0,hs,he⟩ := ht
  have hc : Tendsto (curve (I := I)) (𝓝 0) (𝓝 0) := by
    simpa using (curve (I := I)).continuous.tendsto 0
  have hf : Tendsto (flatten (I := I)) (𝓝 0) (𝓝 0) := by
    simpa using (flatten (I := I)).continuous.tendsto 0
  have h₁ := hs.tendsto
  rw [h0] at h₁
  intro A
  apply (hf.comp (h₁.comp hc)).frequently
  exact ((h A).and_eventually (hc.eventually he)).mono fun x hx => (hx.2 A).trans hx.1

def Lower (P : Type → ℝ → Prop) (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (J : Type) [Fintype J] [Nonempty J],
    P J ε → c * (Real.sqrt ε)⁻¹ ^ r ≤ (Fintype.card J : ℝ)

theorem lower_of_witness (F : Pose I → ℝ) (S : Boxes I)
    (h0 : box S ∈ 𝓝 0) (hF : ∀ x ∈ box S, ContDiffAt ℝ 2 F x)
    (A : RefRank.Cut I) (r : ℕ)
    (hr : ∃ᶠ x in 𝓝 (0:Params I),
      r ≤ (cutMatrix A (fun y => F (Function.curry y)) x).rank) :
    Lower (fun J ε => Cut F S A.1 J ε ε) r := by
  let U := (curve (I := I)) ⁻¹' box S
  have hu : U ∈ 𝓝 (0:Params I) := (curve.continuous.tendsto 0) (by simpa using h0)
  obtain ⟨x,hrx,hx⟩ := (hr.and_eventually (eventually_mem_set.mpr
    (show interior U ∈ 𝓝 (0:Params I) from interior_mem_nhds.mpr hu))).exists
  have hx' : U ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  let G := F ∘ (curve (I := I))
  have hg : ContDiffAt ℝ 2 G x := (hF (curve x) (show x ∈ U from mem_of_mem_nhds hx')).comp
    x (curve (I := I)).contDiff.contDiffAt
  let w := fun (u v : Params I) => curve (cross A.1 (u,v))
  have hw : Assembly S A.1ᶜ (fun (u : U) (v : U) => w u v) := by
    constructor
    · intro u v i
      change (fun d => if i ∈ A.1 then v.val (i,d) else u.val (i,d)) ∈ S i
      by_cases h : i ∈ A.1
      · simp only [if_pos h]
        exact (show curve v.val ∈ box S from v.property) i
      · simp only [if_neg h]
        exact (show curve u.val ∈ box S from u.property) i
    · intro u v v' i hi
      funext d
      change (if i ∈ A.1 then v.val (i,d) else u.val (i,d)) =
        (if i ∈ A.1 then v'.val (i,d) else u.val (i,d))
      simp [Finset.mem_compl.mp hi]
    · intro u u' v i hi
      funext d
      change (if i ∈ A.1 then v.val (i,d) else u.val (i,d)) =
        (if i ∈ A.1 then v.val (i,d) else u'.val (i,d))
      simp [show i ∈ A.1 by simpa using hi]
  have hs : ContDiffAt ℝ 2 (G ∘ cross A.1) (x,x) := by
    apply ContDiffAt.comp (f := cross A.1) _ _ (cross A.1).contDiff.contDiffAt
    rwa [cross_diag]
  obtain ⟨c,hc,h⟩ := cut_lower F S _ U U w hw x x hx' hx' hs
    (hrx.trans (rank_cross A G x hg))
  refine ⟨c,hc,?_⟩
  intro ε hε J _ _ hcut
  apply h ε hε J
  apply Cut.compl
  rwa [compl_compl]

end OSG.Train
