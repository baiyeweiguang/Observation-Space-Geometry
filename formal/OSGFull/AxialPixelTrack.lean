import OSGFull.AxialPixelSquares
open Set ObsGeom
noncomputable section
namespace OSG.Axial
variable {p : ℕ}

def scene (s : Fin p → ℝ) (a t l : ℝ) :=
  let r := optimum p (spread s) a t l
  world r 0 (bestV p a t l r)

theorem track (s : Fin p → ℝ) (hp : 2 ≤ p) (hs : ∑ i, s i = 0) (hA : 0 < spread s)
    (a M : ℝ) (ha : 1 < a) (hb : a < 2) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ window, ∀ l : ℝ, 0 < l → l < ε →
      winner s a t l ∧ value p (spread s) a t l < M := by
  have hp' : (0:ℝ) < p := by positivity
  obtain ⟨ε,hε,he⟩ := uniform_optimum p (spread s) a M hp' hA ha hb hM
  refine ⟨ε,hε,fun t ht l hl hle => ?_⟩
  obtain ⟨hr,hd,hv,hm⟩ := he t ht l hl.le hle
  let r := optimum p (spread s) a t l
  let X := scene s a t l
  obtain ⟨hpos,_,hh,hz⟩ := depth_bounds t r ht hr
  have hd' : 0 < 1-t*r := lt_trans (by norm_num) hd
  have hx : raw s a t l X = value p (spread s) a t l := by
    change raw _ _ _ _ (world r 0 (bestV p a t l r)) = loss p (spread s) a t l r
    rw [total_square _ hp hs _ _ _ _ _ _ hb hl.le hpos.1 hd']
    ring
  refine ⟨⟨X,?_,hx,?_⟩,hv⟩
  · intro j
    change depth _ _ (world r 0 (bestV p a t l r)) j ∈ _
    cases j with
    | none => rw [depth_none];exact hz
    | some j => rw [depth_some]; exact ⟨lt_trans (by norm_num) hh.1,hh.2⟩
  intro Y hY
  have heq : X = Y → value p (spread s) a t l = raw s a t l Y := by
    intro eq;rw [← eq,hx]
  obtain ⟨q,u,v,hq,hq',rfl⟩ := coordinates s hp t Y hY
  have hc : 0 < coeff p (1-t*q) := by unfold coeff;positivity
  have hn : 0 ≤ u^2 + (v-bestV p a t l q)^2 := by positivity
  have hw := total_square s hp hs a t l q u v hb hl.le hq hq'
  have hlower : loss p (spread s) a t l q ≤ raw s a t l (world q u v) := by
    rw [hw]
    exact le_add_of_nonneg_right (mul_nonneg hc.le hn)
  refine ⟨(hm q).1.trans hlower,fun he => ?_,heq⟩
  have hopt : r = q := (hm q).2.mp (le_antisymm (hm q).1 (hlower.trans he.ge))
  have he' : coeff p (1-t*q) * (u^2 + (v-bestV p a t l q)^2) = 0 := by
    linarith only [hw,he,(hm q).1,mul_nonneg hc.le hn]
  have hsq := (mul_eq_zero.mp he').resolve_left hc.ne'
  have hu : u = 0 := by nlinarith [sq_nonneg (v-bestV p a t l q)]
  have hbest : v = bestV p a t l q := by
    apply sub_eq_zero.mp
    nlinarith
  change world r 0 (bestV p a t l r) = _
  rw [hopt,hu,hbest]

theorem winner_minimum (s : Fin p → ℝ) (a t l : ℝ) (h : winner s a t l) :
    (∃! X, visible s t X ∧ raw s a t l X = value p (spread s) a t l) ∧
    sInf (raw s a t l '' {X | visible s t X}) = value p (spread s) a t l := by
  obtain ⟨X,hx,hm,hu⟩ := h
  have hv : visible s t X := fun j => lt_trans (by norm_num) (hx j).1
  refine ⟨⟨X,⟨hv,hm⟩,fun Y hy => ((hu Y hy.1).2.mp hy.2.symm).symm⟩,
    IsLeast.csInf_eq ⟨⟨X,hv,hm⟩,?_⟩⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact (hu Y hy).1

end OSG.Axial
