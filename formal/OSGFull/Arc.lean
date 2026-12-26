import OSGFull.Shortfall
open Matrix Filter Set
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]
abbrev Block (n k : Type) := Matrix (n ⊕ k) (n ⊕ k) ℝ
def schur (W : Block n k) (T : Matrix n n ℝ) :=
  red W.toBlocks₁₁ T W.toBlocks₁₂ W.toBlocks₂₂
def load (W : Block n k) (T : Matrix n n ℝ) (b : X (n ⊕ k)) :=
  rhs T W.toBlocks₁₂ W.toBlocks₂₂ (b ∘ Sum.inl) (b ∘ Sum.inr)
def baseline (W : Block n k) (b : X (n ⊕ k)) :=
  (b ∘ Sum.inr) ⬝ᵥ W.toBlocks₂₂⁻¹ *ᵥ (b ∘ Sum.inr)
def shared (d : X (n ⊕ k)) (T : Matrix n n ℝ) := T⁻¹ *ᵥ (d ∘ Sum.inl)

omit [DecidableEq n] [DecidableEq k] [Fintype n] [Fintype k] in
theorem block_view (W : Block n k) (hp : W.PosDef) :
    W = fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₁₂ᵀ W.toBlocks₂₂ := by
  have e : W.toBlocks₂₁ = W.toBlocks₁₂ᵀ := by
    have hs : W = Wᵀ := by simpa using hp.isHermitian.eq.symm
    ext i j
    exact congrArg (fun Z : Block n k => Z (.inr i) (.inl j)) hs
  rw [← e,fromBlocks_toBlocks]

theorem solve_shared (W : Block n k) (T : Matrix n n ℝ) (b d : X (n ⊕ k))
    (hp : W.PosDef) (ht : IsUnit T) (hd : W *ᵥ d = b) :
    let q := shared d T
    let S := schur W T
    let h := load W T b
    W.toBlocks₂₂.PosDef ∧ S.PosDef ∧ S *ᵥ q = h ∧
      ∀ w, d ⬝ᵥ W *ᵥ d = baseline W b + Query.score S h w + gap S q w := by
  have he := block_view W hp
  obtain ⟨hD,hS⟩ := positive_reduction _ T _ _ (he ▸ hp) ht
  have hb : b = Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) := by funext i; cases i <;> rfl
  have ha := eliminate W.toBlocks₁₁ T W.toBlocks₁₂ W.toBlocks₂₂ (b ∘ Sum.inl) (b ∘ Sum.inr)
    d hD ht (by rw [← he,hd,← hb])
  refine ⟨hD,hS,ha.1,fun w => ?_⟩
  have hq := Query.shortfall (schur W T) (load W T b) w (shared d T)
    (by simpa [schur] using hS.isHermitian.eq) ha.1
  have hh : b ⬝ᵥ d = baseline W b + load W T b ⬝ᵥ shared d T :=
    (congrArg (fun u => u ⬝ᵥ d) hb).trans ha.2
  rw [hd,dotProduct_comm,hh,hq,add_assoc]
  rfl

theorem inv_cont (S : Matrix n n ℝ) (hs : IsUnit S) : ContinuousAt Inv.inv S := by
  apply continuousAt_matrix_inv
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp hs).ne_zero

set_option maxHeartbeats 1000000 in
omit [DecidableEq n] in
theorem schur_cont {H : Set ℝ} {t : ℝ} {W : ℝ → Block n k} {T : ℝ → Matrix n n ℝ}
    (hw : ContinuousWithinAt W H t) (ht : ContinuousWithinAt T H t)
    (hp : (W t).PosDef) :
    ContinuousWithinAt (fun s => schur (W s) (T s)) H t := by
  have hD := pivot _ _ _ (show (fromBlocks (W t).toBlocks₁₁ (W t).toBlocks₁₂
    (W t).toBlocks₁₂ᵀ (W t).toBlocks₂₂).PosDef from (block_view _ hp) ▸ hp)
  have hc : Continuous (fun z : Block n k => z.toBlocks₂₂) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inr
  have hi := (inv_cont _ hD.isUnit).comp_continuousWithinAt (f := fun s => (W s).toBlocks₂₂)
    (hc.continuousAt.comp_continuousWithinAt (f := W) hw)
  have hg : Continuous (fun p : Block n k × Matrix n n ℝ × Matrix k k ℝ =>
      p.2.1ᵀ * (p.1.toBlocks₁₁ - p.1.toBlocks₁₂ * p.2.2 * p.1.toBlocks₁₂ᵀ) * p.2.1) := by
    have hB : Continuous (fun p : Block n k × Matrix n n ℝ × Matrix k k ℝ =>
      p.1.toBlocks₁₂) := continuous_fst.matrix_submatrix Sum.inl Sum.inr
    exact continuous_snd.fst.matrix_transpose.matrix_mul
      ((continuous_fst.matrix_submatrix Sum.inl Sum.inl).sub
      ((hB.matrix_mul continuous_snd.snd).matrix_mul hB.matrix_transpose)) |>.matrix_mul continuous_snd.fst
  exact hg.continuousAt.comp_continuousWithinAt (f := fun s => (W s,T s,(W s).toBlocks₂₂⁻¹)) (hw.prodMk (ht.prodMk hi))

theorem A_cont {f : X n → X m} (y v : X m) {x : ℝ → X n} {t : ℝ} (h : stationaryArc f y v x t) :
    ContinuousAt (fun s => A f y v (s,x s)) t := by
  have hx : ContinuousAt (fun s => (s,x s)) t := continuousAt_id.prodMk h.2.1.continuousAt
  have hg := smoothG (a := (t,x t)) h.1 y v
  have hD := (hg.fderiv_right (m := 2) (by norm_num)).continuousAt.comp (f := fun s => (s,x s)) hx
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hd := continuousAt_pi.mp (hD.clm_apply
    (continuousAt_const (y := ((0:ℝ),(Pi.single j (1:ℝ) : X n))))) i
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.2.1.continuousAt.eventually (h.1.eventually (by norm_num))] with s hs
  change A f y v (s,x s) i j = (fderiv ℝ (G f y v) (s,x s) (0,Pi.single j 1)) i
  rw [stateDerivative (a := (s,x s)) hs]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]
end OSG.Flow
