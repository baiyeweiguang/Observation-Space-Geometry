import OSGFull.MixedBoundBase
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

theorem same_cell {h a b R : ℝ} (hh : 0 < h) (ha : -R ≤ a) (hb : -R ≤ b)
    (he : ⌊(a+R)/h⌋₊ = ⌊(b+R)/h⌋₊) : |a - b| ≤ h := by
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le (a := (a+R)/h)
    (div_nonneg (by linarith) hh.le))
  have h₂ := (le_div_iff₀ hh).mp (Nat.floor_le (a := (b+R)/h)
    (div_nonneg (by linarith) hh.le))
  have h₃ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((a+R)/h))
  have h₄ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((b+R)/h))
  rw [he] at h₁ h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem grid (Z : Set (Coord r)) (R h : ℝ) (hn : Z.Nonempty) (hh : 0 < h)
    (hb : ∀ z ∈ Z, ‖z‖ ≤ R) :
    ∃ p : (Fin r → Fin (⌊2*R/h⌋₊ + 1)) → Z, ∀ z ∈ Z, ∃ i, ‖(p i : Coord r) - z‖ ≤ h := by
  classical
  let n := ⌊2*R/h⌋₊ + 1
  have hc (z : Z) (i : Fin r) : -R ≤ z.val i ∧ z.val i ≤ R := by
    have hv := (norm_le_pi_norm z.val i).trans (hb z.val z.property)
    rw [Real.norm_eq_abs] at hv
    exact abs_le.mp hv
  have he (z : Z) (i : Fin r) : ⌊(z.val i + R) / h⌋₊ < n := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hc z i).2]) hh.le)
  let key (z : Z) (i : Fin r) : Fin n := ⟨_,he z i⟩
  let p (i : Fin r → Fin n) : Z :=
    if h : ∃ z, key z = i then h.choose else ⟨hn.some,hn.some_mem⟩
  have hp (z : Z) : key (p (key z)) = key z := by
    have ha : ∃ y, key y = key z := ⟨z,rfl⟩
    dsimp only [p]
    rw [dif_pos ha]
    exact ha.choose_spec
  refine ⟨p,?_⟩
  intro z hz
  let y : Z := ⟨z,hz⟩
  refine ⟨key y,(pi_norm_le_iff_of_nonneg hh.le).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  exact same_cell hh (hc (p (key y)) i).1 (hc y i).1
    (congrArg Fin.val (congrFun (hp y) i))

theorem sampling_count (r : ℕ) (R L ε : ℝ) (hR : 0 ≤ R) (hL : 0 < L)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ L * h ^ 2 ≤ ε ∧
      (Fintype.card (Fin r → Fin (⌊2*R/h⌋₊ + 1)) : ℝ) ≤
        (2*R*Real.sqrt L + 1)^r * (Real.sqrt ε)⁻¹ ^ r := by
  have hs := Real.sqrt_pos.mpr hε
  have hl := Real.sqrt_pos.mpr hL
  let h := Real.sqrt ε / Real.sqrt L
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,hh,?_,?_⟩
  · unfold h
    rw [div_pow,Real.sq_sqrt hε.le,Real.sq_sqrt hL.le,mul_div_cancel₀ _ hL.ne']
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    apply (add_le_add_left (Nat.floor_le (a := 2*R/h) (by positivity)) 1).trans
    rw [show 2*R/h = 2*R*Real.sqrt L / Real.sqrt ε by unfold h; field_simp,← div_eq_mul_inv]
    rw [div_add_one hs.ne']
    exact div_le_div_of_nonneg_right (add_le_add_right (Real.sqrt_le_one.mpr hε') _) hs.le

end OSG.MixedBound
