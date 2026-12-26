import OSGFull.Uniform
import ObsGeom.SpectrumPacking
open ObsGeom Set
noncomputable section
namespace OSG.Packing
abbrev Vec := Fin 5 → ℝ
def cube : Set Vec := Icc (fun _ => -1) (fun _ => 1)
def count (B q ε : ℝ) := ⌈B / Real.sqrt (q*ε/5)⌉₊
def width (q ε : ℝ) := 2*Real.sqrt (q*ε/5)
variable {B q ε : ℝ}
theorem quantize (hB : 0 < B) (hq : 0 < q) (he : 0 < ε) :
    ∃ enc : ℝ → Fin (count B q ε), ∀ x y, |x| ≤ B → |y| ≤ B →
      enc x = enc y → |x-y| ≤ width q ε := by
  let h := width q ε
  let n := count B q ε
  have hh : 0 < h := by unfold h width; positivity
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : 2*B/h ≤ (n : ℝ) := by
    rw [show 2*B/h = B/Real.sqrt (q*ε/5) by unfold h width;ring]
    exact Nat.le_ceil _
  let f := fun a : ℝ => (a+B)/h
  let c := fun a => min (n-1) ⌊f a⌋₊
  have aux (a : ℝ) (ha : |a| ≤ B) : (c a:ℝ) ≤ f a ∧ f a ≤ (c a:ℝ)+1 := by
    have hp : 0 ≤ f a := div_nonneg (by linarith [(abs_le.mp ha).1]) hh.le
    refine ⟨(Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hp),?_⟩
    rcases le_total (n-1) ⌊f a⌋₊ with hlo|hhi
    · rw [show c a=n-1 from min_eq_left hlo,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
      exact (div_le_div_of_nonneg_right (by linarith [(abs_le.mp ha).2] : a+B ≤ 2*B) hh.le).trans hn'
    · rw [show c a=⌊f a⌋₊ from min_eq_right hhi]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨fun a => ⟨c a, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩,?_⟩
  intro x y hx hy hxy
  have e : c x = c y := congrArg Fin.val hxy
  have hx' := aux x hx
  rw [e] at hx'
  have hy' := aux y hy
  unfold f at hx' hy'
  rw [le_div_iff₀ hh,div_le_iff₀ hh] at hx' hy'
  change |x-y| ≤ h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bound_count (hB : 0 < B) (hq : 0 < q) (he : 0 < ε) (he' : ε ≤ 1) :
    (count B q ε : ℝ)^5 ≤ (B/Real.sqrt (q/5)+1)^5/(Real.sqrt ε)^5 := by
  have hp : 0 < Real.sqrt ε := by positivity
  have hm : Real.sqrt ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩
  have hh := (Nat.ceil_lt_add_one (show 0 ≤ B/Real.sqrt (q*ε/5) by positivity)).le
  rw [show q*ε/5=q/5*ε by ring,Real.sqrt_mul (by positivity)] at hh
  rw [← div_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 5
  unfold count
  rw [show q*ε/5=q/5*ε by ring,Real.sqrt_mul (by positivity)]
  apply hh.trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ Real.sqrt (q/5) by positivity)]

variable {W C : Type} [Fintype C]
theorem representatives (hB : 0 < B) (hq : 0 < q) (he : 0 < ε)
    (tag : W → C) (z : W → Vec) (hb : ∀ w i, |z w i| ≤ B) :
    ∃ R : Set W, R.Finite ∧ R.ncard ≤ Fintype.card C * (count B q ε)^5 ∧
      ∀ x, ∃ w ∈ R, tag x = tag w ∧ ∀ i, |z x i-z w i| ≤ width q ε := by
  obtain ⟨enc,henc⟩ := quantize hB hq he
  let U := C × (Fin 5 → Fin (count B q ε))
  let addr := fun w : W => (tag w,fun i => enc (z w i))
  have pick (a : range addr) : ∃ w, addr w = a.val := a.property
  choose f hf using pick
  have hf' : (range addr).Finite := Set.toFinite _
  letI := hf'.fintype
  refine ⟨range f,finite_range _,?_,fun x => ?_⟩
  · rw [← Set.image_univ]
    apply le_trans (Set.ncard_image_le (Set.finite_univ))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    have hin : Function.Injective (fun a : range addr => (a.val : U)) := Subtype.val_injective
    apply (Fintype.card_le_of_injective _ hin).trans_eq
    simp
  · let a : range addr := ⟨addr x,mem_range_self _⟩
    have hh : addr x=addr (f a) := (hf a).symm
    exact ⟨f a,mem_range_self _,congrArg Prod.fst hh,fun i =>
      henc _ _ (hb _ _) (hb _ _) (congrFun (congrArg Prod.snd hh) i)⟩
end OSG.Packing
