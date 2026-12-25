import Circuit.Core

namespace Circuit
noncomputable section
open Finset
variable {I P R : Type*}

theorem resample_identity (x p r a d : ℝ) (hd : 0<d) :
    (a + (p-r)^2/(4*d) + r*x + d*x^2) - (a+p*x) =
    (r-(p-2*d*x))^2/(4*d) := by
  field_simp
  ring

theorem grid_identity [Fintype I] (x p r A : I → ℝ) (a d : ℝ) (hd : 0<d) :
    (a + (∑ i, (p i-r i)^2/(4*d)) +
      ∑ i, ((A i+d)*(x i)^2+r i*x i)) -
    (a + ∑ i, (A i*(x i)^2+p i*x i)) =
      ∑ i, (r i-(p i-2*d*x i))^2/(4*d) := by
  rw [add_assoc,add_sub_add_left_eq_sub,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  field_simp
  ring

theorem grid_cost [Fintype I] (x p r : I → ℝ) (d h : ℝ) (hd : 0<d)
    (he : ∀ i, |r i-(p i-2*d*x i)| ≤ h) :
    (∑ i, (r i-(p i-2*d*x i))^2/(4*d)) ≤ Fintype.card I*h^2/(4*d) := by
  calc
    _ ≤ ∑ _i : I, h^2/(4*d) := by
      apply sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem cost_range {a b x d L : ℝ} (hd : 0≤d) (ha : |a|≤L) (hx : |x|≤1)
    (hb : b = a-2*d*x) : |b| ≤ L+2*d := by
  rw [hb]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d)]
  exact add_le_add ha ((mul_le_mul_of_nonneg_left hx (by positivity : 0≤2*d)).trans
    (mul_one _).le)

theorem envelope_upper [Nonempty P] [Nonempty R] (f : P → ℝ) (g : P → R → ℝ)
    (e : ℝ) (hf : BddBelow (Set.range f))
    (lo : ∀ p r, f p ≤ g p r) (hi : ∀ p, ∃ r, g p r ≤ f p+e) :
    iInf f ≤ ⨅ p, ⨅ r, g p r ∧ (⨅ p, ⨅ r, g p r) ≤ iInf f+e := by
  have b (p : P) := bounded (f p) (lo p)
  have l (p : P) : iInf f ≤ ⨅ r, g p r := le_ciInf fun r => (ciInf_le hf p).trans (lo p r)
  refine ⟨le_ciInf l,?_⟩
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro p
  obtain ⟨r,hr⟩ := hi p
  exact sub_le_iff_le_add.mpr (((ciInf_le (bounded (iInf f) l) p).trans
    (ciInf_le (b p) r)).trans hr)

theorem budget_share (w eps H D : ℝ) (hw : 0<w) (hH : 0<H) (hD : 0<D)
    (h : ℝ) (hh : h^2 ≤ 4*(w/H)^2*eps/D) :
    D*h^2/(4*(w/H)) ≤ w*eps/H := by
  apply (div_le_iff₀ (by positivity)).mpr
  have k := (le_div_iff₀ hD).mp hh
  convert k using 1 <;> ring

theorem mass_sum (s t k e : ℝ) :
    s*k*e+t*k*e+(s+t)*e=(s+t)*(k+1)*e := by ring

end
end Circuit
