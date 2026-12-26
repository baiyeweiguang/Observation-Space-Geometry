import OSGFull.SlotFlat
open Set Filter Matrix OSG.Flow OSG.Train OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]

def primary (F : Pose I → ℝ) (A : I → ℝ) := flat (penalty A 0 - F)

theorem tilt_identity (F : Pose I → ℝ) (A : I → ℝ) (p : Params I) :
    Leg.tilt (primary F A) p = flat (penalty A (nest p)-F) := by
  funext x
  have h : p ⬝ᵥ x = ∑ i, nest p i ⬝ᵥ nest x i := by rw [dotProduct,Fintype.sum_prod_type];rfl
  simp only [Leg.tilt,primary,flat,Function.comp_apply,Pi.sub_apply,h,penalty,charge,
    Pi.zero_apply,zero_dotProduct,add_zero,Finset.sum_add_distrib]
  ring

theorem dual_flat (F : Pose I → ℝ) (S : Boxes I) (A : I → ℝ) :
    flat (dual F S A) = Leg.slot (primary F A) (pack '' box S) := by
  funext p
  change sSup _ = sSup _
  congr 1
  rw [tilt_identity,Set.image_image]
  apply congrArg (fun f => f '' box S)
  funext x
  simp only [Function.comp_apply,flat,nested,Pi.sub_apply,neg_sub]

theorem interior_pack {S : Boxes I} {x : Pose I} (hx : x ∈ interior (box S)) :
    pack x ∈ interior (pack '' box S) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h := (nest (I := I)).continuous.tendsto (pack x)
  have hm : (nest (I := I)) ⁻¹' box S ∈ 𝓝 (pack x) := h (mem_interior_iff_mem_nhds.mp hx)
  apply Filter.mem_of_superset hm
  intro p hp
  exact ⟨nest p,hp,rfl⟩

variable [DecidableEq I] {F : Pose I → ℝ} {A : I → ℝ} {S : Boxes I}

theorem regular (hs : Windows S) (hp : Positive (penalty A 0-F) (box S)) :
    Leg.Regular (primary F A) (pack '' box S) := by
  have h := positive_flat hp
  refine ⟨(box_compact hs).image pack_smooth.continuous,?_,
    fun y hy => (h y hy).1.differentiableAt (by norm_num),
    fun y hy => row_diff (h y hy).1,fun y hy => j_pos (h y hy).1 (h y hy).2⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  exact ⟨_,box_convex hs hx hy ha hb he,rfl⟩

def slope (F : Pose I → ℝ) (A : I → ℝ) (x : Pose I) :=
  nest (-Flow.row (primary F A) (pack x))

theorem slope_zero (A : I → ℝ) (hm : IsLocalMin F 0) (hf : DifferentiableAt ℝ F 0) :
    slope F A 0 = 0 := by
  have h : fderiv ℝ (penalty A 0-F) 0=0 := by
    rw [fderiv_sub ((fixed_smooth A 0).differentiable (by simp) _) hf,penalty_zero,
      hm.fderiv_eq_zero,sub_zero]
  have hd := ((fixed_smooth A 0).differentiable (by simp) 0).sub hf
  have he : fderiv ℝ (primary F A) (pack 0)=0 := by
    have hu := (hd.hasFDerivAt.comp (f := nest) (pack 0) (nest (I := I)).hasFDerivAt).fderiv
    rw [h] at hu
    exact hu
  have hr : Flow.row (primary F A) (pack 0) = 0 := by funext k;simp [Flow.row,he]
  rw [slope,hr,neg_zero,map_zero]

theorem slope_cont (hs : Windows S) (h₀ : box S ∈ 𝓝 0)
    (hp : Positive (penalty A 0-F) (box S)) : ContinuousAt (slope F A) 0 :=
  (nest (I := I)).continuous.continuousAt.comp
    ((((regular hs hp).twice _ (mem_image_of_mem pack (mem_of_mem_nhds h₀))).continuousAt.comp
      pack_smooth.continuous.continuousAt).neg)

theorem slope_value (hs : Windows S) (hp : ∀ p, Positive (penalty A p-F) (box S))
    {x : Pose I} (hx : x ∈ interior (box S)) :
    (J (Flow.row (flat (dual F S A))) (pack (slope F A x))) =
      (J (Flow.row (primary F A)) (pack x))⁻¹ := by
  let p := pack (slope F A x)
  have h := regular hs (hp 0)
  have hx' := interior_pack hx
  have h0 : fderiv ℝ (Leg.tilt (primary F A) p) (pack x)=0 := by
    have hd : HasFDerivAt (Leg.tilt (primary F A) p)
        (fderiv ℝ (primary F A) (pack x) + Leg.pair p) (pack x) :=
      (h.diff _ (interior_subset hx')).hasFDerivAt.add (Leg.pair p).hasFDerivAt
    rw [hd.fderiv]
    ext v
    change fderiv ℝ (primary F A) (pack x) v + ((-Flow.row (primary F A) (pack x)) ⬝ᵥ v) = 0
    rw [← row_dot,neg_dotProduct,add_neg_cancel]
  have ht : Positive (Leg.tilt (primary F A) p) (pack '' box S) := by
    rw [tilt_identity]
    exact positive_flat (hp (nest p))
  have hm := ht.minimum h.convex (interior_subset hx') h0
  rw [dual_flat]
  exact (Leg.at_interior h hx' hm).2.2.2

end OSG.Slot
