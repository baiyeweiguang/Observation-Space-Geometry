import OSGFull.TrainTaylor
import OSGFull.TrainSlopes
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

variable [Fintype I]

def Dictionary (K : Pose I → ℝ) (S : Boxes I) (f : I → J → Camera → ℝ) (ε : ℝ) : Prop :=
  (∀ i j, ContinuousOn (f i j) (S i)) ∧ ∀ x ∈ box S, ∃ a : I → J, ∀ y ∈ box S,
    K y - (∑ i, f i (a i) (y i)) ≤ K x - (∑ i, f i (a i) (x i)) + ε

def names : DOF ≃ Fin 6 := Fintype.equivOfCardEq (by simp [DOF])

variable [DecidableEq I]
def target (L : ℝ) (K : Pose I → ℝ) (i : I) (x : Pose I) : Coord 6 :=
  fun d => slope L (fderiv ℝ K x) x i (names.symm d)

theorem target_cont (L : ℝ) (K : Pose I → ℝ) (i : I) (x : Pose I)
    (h : ContDiffAt ℝ 2 K x) : ContinuousAt (target L K i) x := by
  apply continuousAt_pi.mpr
  intro d
  unfold target slope
  have hd := h.continuousAt_fderiv (by norm_num)
  exact (hd.clm_apply continuousAt_const).sub (continuousAt_const.mul
    (((continuous_apply (names.symm d)).comp (continuous_apply i)).continuousAt))

theorem ambient [Nonempty I] (K : Pose I → ℝ) (S : Boxes I) (hs : Windows S)
    (h : ∀ x ∈ box S, ContDiffAt ℝ 2 K x) :
    Growth (fun J ε => ∃ f : I → J → Camera → ℝ, Dictionary K S f ε) 6 := by
  obtain ⟨L,hL,hF⟩ := upper_taylor K (box S) (box_compact hs) (box_convex hs) h
  let W := ⋃ i, target L K i '' box S
  have hw : IsCompact W := isCompact_iUnion fun i =>
    (box_compact hs).image_of_continuousOn
      (fun x hx => (target_cont L K i x (h x hx)).continuousWithinAt)
  have hmem (i : I) (x : Pose I) (hx : x ∈ box S) : target L K i x ∈ W :=
    mem_iUnion.mpr ⟨i,x,hx,rfl⟩
  have hn : W.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨x,hx⟩ := box_nonempty hs
    exact ⟨_,hmem i x hx⟩
  let B := (Fintype.card I : ℝ) * 6
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,hnet⟩ := net W hw hn B hB
  refine ⟨C,hC,?_⟩
  intro ε hε he
  obtain ⟨m,p,hm,hp⟩ := hnet ε hε he
  obtain ⟨j,_⟩ := hp hn.some hn.some_mem
  let q := fun (j : Fin m) (d : DOF) => (p j).val (names d)
  let f := fun (_ : I) j => bill (L+1) (q j)
  refine ⟨m,j.pos,hm,f,fun _ j => (bill_cont _ _).continuousOn,?_⟩
  intro x hx
  choose a ha using fun i => hp _ (hmem i x hx)
  refine ⟨a,?_⟩
  intro y hy
  have hnear : ∀ i d, (q (a i) d - slope L (fderiv ℝ K x) x i d) ^ 2 ≤ ε / B := by
    intro i d
    have hle := norm_le_pi_norm ((p (a i)).val - target L K i x) (names d)
    have hq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ((le_div_iff₀' hB).mpr (ha i))
    simpa only [Real.norm_eq_abs,sq_abs,Pi.sub_apply,target,Equiv.symm_apply_apply] using hq
  have hb := slope_major L (ε/B) hL (fderiv ℝ K x) x y (q ∘ a) hnear
  rw [← mul_assoc,show (Fintype.card I:ℝ) * 6 * (ε/B) = ε from mul_div_cancel₀ _ hB.ne'] at hb
  simp only [f,Function.comp_apply] at hb ⊢
  linarith [hF x hx y hy]

end OSG.Train
