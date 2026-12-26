import OSGFull.WidthError
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n d K : ℕ}

abbrev Slot (K : ℕ) := Fin (K-1) ⊕ Fin K ⊕ Fin K

def record (K : ℕ) (x : Knots n) : Slot K → ℝ :=
  Sum.elim (fun i => loc x K (i.val+1))
    (Sum.elim (fun j => first x K j.val) (fun j => second x K j.val))

theorem record_cont (K : ℕ) : Continuous (record (n := n) K) := by
  apply continuous_pi
  rintro (i|j|j)
  · exact pos_cont _
  · change Continuous (fun x : Knots n => first x K j.val)
    unfold first mass pause step stop start
    fun_prop
  · change Continuous (fun x : Knots n => second x K j.val)
    unfold second mass pause step stop start
    fun_prop

def pack (e : Slot K ↪ Fin d) (z : Slot K → ℝ) (j : Fin d) :=
  ∑ i, if e i = j then z i else 0

theorem pack_cont (e : Slot K ↪ Fin d) : Continuous (pack e) := by
  apply continuous_pi
  intro j
  unfold pack
  apply continuous_finset_sum
  intro i _
  by_cases h : e i=j
  · simp only [if_pos h];exact continuous_apply i
  · simp only [if_neg h];exact continuous_const

theorem pack_read (e : Slot K ↪ Fin d) (z : Slot K → ℝ) :
    pack e z ∘ e = z := by
  funext i
  simp [pack,e.injective.eq_iff]

def location (z : Slot K → ℝ) (j : ℕ) :=
  if j = 0 then 0 else if h : j-1 < K-1 then z (.inl ⟨j-1,h⟩) else 1

theorem location_read (hn : 0 < n) (hk : 0 < K) (x : Knots n) (hx : admissible x)
    (j : ℕ) (hj : j ≤ K) : location (record K x) j = loc x K j := by
  obtain ⟨h₀,h₁⟩ := loc_edges hn hk hx
  unfold location
  split
  · rename_i he;subst j;exact h₀.symm
  split
  · change loc x K (j-1+1) = _
    rw [show j-1+1=j by omega]
  · rw [show j=K by omega];exact h₁.symm

def unpack (z : Slot K → ℝ) (s : ℝ) :=
  ∑ j : Fin K, let l := location z j.val
               let r := location z (j.val+1)
               decode l r (2/(K:ℝ)-(r-l)) (z (.inr (.inl j))) (z (.inr (.inr j))) s

theorem unpack_read (hn : 0 < n) (hk : 0 < K) (x : Knots n) (hx : admissible x)
    (s : ℝ) : unpack (record K x) s = ∑ j : Fin K, approx x K j.val s := by
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [location_read hn hk x hx _ j.isLt.le,location_read hn hk x hx _ j.isLt]
  rfl

theorem slots (hd : 2 ≤ d) :
    let k := (d+1)/3
    0 < k ∧ Fintype.card (Slot k) ≤ Fintype.card (Fin d) := by
  simp only [Slot,Fintype.card_sum,Fintype.card_fin];omega

end OSG.Width
