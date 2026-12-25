import Circuit.Grid
import Circuit.Merge

namespace Circuit
noncomputable section
variable {I P R : Type*} [Fintype I] [Nonempty P] [Nonempty R]

def atom (x A p : I → ℝ) (a : ℝ) := a + ∑ i, (A i * x i ^ 2 + p i*x i)

def penalty (d : ℝ) (p r : I → ℝ) := ∑ i, (p i-r i)^2/(4*d)

theorem min_const (f : P → ℝ) (c : ℝ) (hf : BddBelow (Set.range f)) :
    (⨅ p, f p+c) = iInf f + c := by
  have h (p : P) : iInf f+c ≤ f p+c := add_le_add_left (ciInf_le hf p) _
  apply le_antisymm _ (le_ciInf h)
  rw [← sub_le_iff_le_add]
  exact le_ciInf fun p => sub_le_iff_le_add.mpr (ciInf_le (bounded _ h) p)

/-- Coefficient-only regridding with an arbitrary input dictionary. -/
theorem bank_bound (x A : I → ℝ) (p : P → I → ℝ) (r : R → I → ℝ) (a : P → ℝ)
    (d h : ℝ) (hd : 0 < d)
    (hf : BddBelow (Set.range fun j => atom x A (p j) (a j)))
    (cover : ∀ j, ∃ k, ∀ i, |r k i-(p j i - 2*d*x i)| ≤ h) :
    let old := ⨅ j, atom x A (p j) (a j)
    let new := ⨅ k, atom x (fun i => A i+d) (r k)
      (⨅ j, a j + penalty d (p j) (r k))
    old ≤ new ∧ new ≤ old + Fintype.card I*h^2/(4*d) := by
  let f := fun j => atom x A (p j) (a j)
  let g := fun j k => atom x (fun i => A i+d) (r k) (a j + penalty d (p j) (r k))
  have he (j : P) (k : R) : g j k - f j =
      ∑ i, (r k i-(p j i - 2*d*x i))^2/(4*d) :=
    grid_identity x (p j) (r k) A (a j) d hd
  have lo (j : P) (k : R) : f j ≤ g j k := by
    rw [← sub_nonneg,he]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hi (j : P) : ∃ k, g j k ≤ f j + Fintype.card I*h^2/(4*d) := by
    obtain ⟨k,hk⟩ := cover j
    exact ⟨k,by rw [← sub_le_iff_le_add',he]; exact grid_cost x (p j) (r k) d h hd hk⟩
  have b := envelope_upper f g _ hf lo hi
  rw [projection g (iInf f) (fun j k => (ciInf_le hf j).trans (lo j k))] at b
  have eqv (k : R) : (⨅ j, g j k) = atom x (fun i => A i+d) (r k)
      (⨅ j, a j + penalty d (p j) (r k)) := by
    let c := ∑ i, ((A i+d)*x i^2 + r k i*x i)
    apply min_const _ c
    apply bounded (iInf f-c)
    intro j
    exact sub_le_iff_le_add.mpr ((ciInf_le hf j).trans (lo j k))
  simp_rw [eqv] at b
  exact b

theorem merge_budget {a b c d t w u k r : ℝ} (ha : a≤b ∧ b≤a+w*k*r)
    (hc : c≤d ∧ d≤c+u*k*r) (hs : b+d≤t ∧ t≤b+d+(w+u)*r) :
    a+c≤t ∧ t≤a+c+(w+u)*(k+1)*r := by
  rw [← mass_sum]
  constructor <;> linarith


theorem midpoint_identity (A p a x y : ℝ) :
    (A*x^2+p*x+a+A*y^2+p*y+a)/2 -
      (A*((x+y)/2)^2+p*((x+y)/2)+a) = A*(x-y)^2/4 := by ring

theorem active_diameter (A p a x y e : ℝ)
    (h0 : 0≤A*((x+y)/2)^2+p*((x+y)/2)+a)
    (hx : A*x^2+p*x+a≤e) (hy : A*y^2+p*y+a≤e) : A*(x-y)^2 ≤ 4*e := by
  linarith [midpoint_identity A p a x y]

end
end Circuit
