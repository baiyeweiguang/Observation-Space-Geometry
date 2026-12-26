import OSGPath.Flow
import ObsGeom.SpectrumSecant
noncomputable section
namespace OSG.FiniteStep
open Set
variable {V : Type} [NormedAddCommGroup V]

theorem two_sided (r m D : V) (L U : ℝ) (hl : L ≤ ‖D‖) (hu : ‖D‖ ≤ U) :
    (U < ‖r‖ - ‖m‖ → ‖m+D‖^2 < ‖r‖^2) ∧
    (‖r‖ + ‖m‖ < L → ‖r‖^2 < ‖m+D‖^2) := by
  have h := norm_sub_le (m+D) m
  rw [add_sub_cancel_left] at h
  constructor
  · intro he
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by linarith [norm_add_le m D])
  · intro he
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by linarith)

theorem interval [InnerProductSpace ℝ V] (r g : V) (D : ℝ → V) (K t₀ : ℝ)
    (hg : g ≠ 0) (ho : inner ℝ r g = -‖g‖^2)
    (hk : 0 ≤ K) (h₀ : t₀ ≤ 1)
    (he : ∀ t ∈ Ioc (0:ℝ) t₀, ‖D t‖ ≤ K*t^2) :
    ∀ t ∈ Ioc (0:ℝ) t₀, t < 2*‖g‖^2/(‖g‖^2+2*K*‖r‖) →
      ‖r+t • g+D t‖^2 < ‖r‖^2 := by
  intro t ht h
  have hp := ht.1
  have htt := ht.2.trans h₀
  have hgp : 0 < ‖g‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hd := (lt_div_iff₀ (add_pos_of_pos_of_nonneg hgp
    (mul_nonneg (mul_nonneg (by norm_num) hk) (norm_nonneg _)))).mp h
  have hlin : ‖r+t • g‖^2 = ‖r‖^2 - t*(2-t)*‖g‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,ho,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    ring
  have hm : ‖r+t • g‖ ≤ ‖r‖ := by
    by_contra! hs
    have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hs
    linarith [mul_nonneg (mul_nonneg hp.le (show 0 ≤ 2-t by linarith)) hgp.le]
  apply (two_sided r (r+t • g) (D t) _ _ le_rfl (he t ht)).1
  by_contra! hf
  have hm' := mul_le_mul_of_nonneg_right hf (add_nonneg (norm_nonneg r) (norm_nonneg (r+t • g)))
  have hm'' := mul_le_mul_of_nonneg_left hm (mul_nonneg hk (sq_nonneg t))
  linarith only [hm',hm'',hlin,mul_lt_mul_of_pos_left hd hp]

def rangeOn {U : Type} (F : ℝ → U → ℝ) (I : Set ℝ) := {z | ∃ x ∈ I, ∃ u, F x u = z}

theorem endpoint {U : Type} [Nonempty U] (I grid : Set ℝ) (F p : ℝ → U → ℝ)
    (C δ : ℝ) (hC : 0 ≤ C) (hI : I.Nonempty) (hs : grid ⊆ I)
    (hb : BddBelow (rangeOn F I))
    (hmesh : ∀ x ∈ I, ∃ l ∈ grid, ∃ r ∈ grid, l ≤ x ∧ x ≤ r ∧ r-l ≤ δ)
    (h : ∀ x ∈ I, ∀ y ∈ I, ∀ u, F y u ≤ F x u + p x u*(y-x)+C*(y-x)^2) :
    sInf (rangeOn F I) ≤ sInf (rangeOn F grid) ∧
    sInf (rangeOn F grid) ≤ sInf (rangeOn F I) + C*δ^2/4 := by
  obtain ⟨x,hx⟩ := hI
  obtain ⟨l,hl,_⟩ := hmesh x hx
  obtain ⟨u⟩ := ‹Nonempty U›
  have hsub : rangeOn F grid ⊆ rangeOn F I := by
    rintro _ ⟨y,hy,k,rfl⟩
    exact ⟨y,hs hy,k,rfl⟩
  refine ⟨le_csInf ⟨F l u,l,hl,u,rfl⟩ (fun _ hz => csInf_le hb (hsub hz)),?_⟩
  refine sub_le_iff_le_add.mp (le_csInf ⟨F x u,x,hx,u,rfl⟩ ?_)
  rintro _ ⟨y,hy,v,rfl⟩
  obtain ⟨a,ha,b,hb',hl',hr',hd⟩ := hmesh y hy
  have hw := ObsGeom.sc_endpoints hl' hr' hC (h y hy a (hs ha) v) (h y hy b (hs hb') v)
  have hmin : sInf (rangeOn F grid) ≤ min (F a v) (F b v) :=
    le_min (csInf_le (hb.mono hsub) ⟨a,ha,v,rfl⟩) (csInf_le (hb.mono hsub) ⟨b,hb',v,rfl⟩)
  have hh : (b-a)^2 ≤ δ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ δ+(b-a) by linarith)]
  linarith [mul_le_mul_of_nonneg_left hh hC]
end OSG.FiniteStep
