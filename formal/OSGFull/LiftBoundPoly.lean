import OSGFull.LiftBoundRolle
open Set Polynomial
noncomputable section
namespace OSG.LiftBound

variable {R : Type} [CommRing R]

/-- Division with the leading coefficient retained as a multiplier. Only
the vanishing condition on the divisor's roots is needed here. -/
theorem remainder_test (p q : R[X]) (hp : p.natDegree ≠ 0) :
    ∃ u : R[X], u.natDegree < p.natDegree ∧
    ∀ (e : R →+* ℝ) (x : ℝ), e p.leadingCoeff ≠ 0 → (p.map e).eval x = 0 →
      ((q.map e).eval x = 0 ↔ (u.map e).eval x = 0) := by
  induction q using WellFounded.induction (measure (fun q : R[X] => q.natDegree)).wf with
  | h q ih =>
    by_cases h : q.natDegree < p.natDegree
    · exact ⟨q,h,fun _ _ _ _ => Iff.rfl⟩
    let n := q.natDegree - p.natDegree
    have en : p.natDegree + n = q.natDegree := Nat.add_sub_of_le (le_of_not_gt h)
    let v := C p.leadingCoeff * q - C q.leadingCoeff * (p * X^n)
    have hv : v.natDegree ≤ q.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _)
        ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
      exact (Nat.add_le_add_left (natDegree_X_pow_le n) p.natDegree).trans en.le
    have he : v.coeff q.natDegree = 0 := by
      have e : (p * X^n).coeff q.natDegree = p.leadingCoeff := by
        rw [← en,coeff_mul_X_pow,coeff_natDegree]
      unfold v
      rw [coeff_sub,coeff_C_mul,coeff_C_mul,e,coeff_natDegree,mul_comm,sub_self]
    have hlt : v.natDegree < q.natDegree := by
      refine lt_of_le_of_ne hv (fun eq => ?_)
      rw [← eq,coeff_natDegree,leadingCoeff_eq_zero] at he
      rw [he,natDegree_zero] at eq
      omega
    obtain ⟨u,hu,ht⟩ := ih v hlt
    refine ⟨u,hu,fun e x hl hz => ?_⟩
    rw [← ht e x hl hz]
    simp [v,hz,hl]

abbrev EvalPath (R : Type) [CommRing R] := Time → (R →+* ℝ)
def value (e : EvalPath R) (p : R[X]) : Family := fun t x => (p.map (e t)).eval x
def Regular (e : EvalPath R) := ∀ c, Continuous (fun t => e t c)
def Fixed (e : EvalPath R) (S : Finset R) := ∀ c ∈ S, Flat fun t => e t c

variable {e : EvalPath R}
theorem value_cont (he : Regular e) (p : R[X]) : SmoothFamily (value e p) := by
  unfold SmoothFamily value
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.map_monomial,eval_monomial]
    exact ((he a).comp continuous_fst).mul (continuous_snd.pow n)

theorem splits_derivative (e : EvalPath R) (p : R[X]) :
    Splits (value e p) (nodes (value e (derivative p))) := by
  intro t x hx y hy h he
  let q := p.map (e t)
  obtain ⟨z,hz,he'⟩ := exists_hasDerivAt_eq_zero h q.continuous.continuousOn he
    (fun w _ => q.hasDerivAt w)
  refine ⟨z,⟨⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩,Or.inr (Or.inr ?_)⟩,hz⟩
  unfold value
  rw [← derivative_map]
  exact he'

theorem finite_nodes {p : R[X]} (h : ∀ t, p.map (e t) ≠ 0) (s) :
    (nodes (value e p) s).Finite := by
  classical
  refine (((p.map (e s)).roots.toFinset.finite_toSet.insert 1).insert 0).subset ?_
  rintro x ⟨_,hx⟩
  rcases hx with h|h|hz
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Multiset.mem_toFinset.mpr ((mem_roots (h s)).mpr hz)))

theorem respects_roots {f k : Family} (g : Grid (nodes f))
    (h₀ : Flat (fun t => k t 0)) (h₁ : Flat (fun t => k t 1))
    (h : ∀ x : Curve, Section (nodes f) x → (∀ t, f t (x t)=0) → Flat (fun t => k t (x t))) :
    Respects k (nodes f) := by
  intro x hx
  by_cases a : ∃ t, x t=0
  · obtain ⟨t,ht⟩ := a
    have : x = fun _ => 0 := g.rigid hx ⟨continuous_const,g.zero⟩ (t := t) ht
    rw [this]
    exact h₀
  by_cases b : ∃ t, x t=1
  · obtain ⟨t,ht⟩ := b
    have : x = fun _ => 1 := g.rigid hx ⟨continuous_const,g.one⟩ (t := t) ht
    rw [this]
    exact h₁
  exact h x hx (fun t => (((hx.2 t).2.resolve_left (fun e => a ⟨t,e⟩)).resolve_left
    (fun e => b ⟨t,e⟩)))

end OSG.LiftBound
