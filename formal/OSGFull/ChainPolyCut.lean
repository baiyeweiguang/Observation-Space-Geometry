import OSGFull.ChainPolyUnique
open Finset
noncomputable section
namespace OSG.ChainPoly
variable {ι Z : Type} {T : ℕ}

def cut (i : Node T) (u v : Plan ι Z T) : Plan ι Z T :=
  (fun j => if j.val < i.val then u.1 j else v.1 j,
   fun j => if j.val < i.val then u.2 j else v.2 j)

/-- The second term fixes all unused variables, including the copy of the interface.
It contributes the constant optimal cost after minimization. -/
def coupled (G : Stage ι Z T) (i : Node T) (a : Plan ι Z T) (z : V ι × Plan ι Z T) :=
  before G i (replace z.2 i z.1) + cost G (cut i a z.2)

theorem cut_mem {K : Node T → Set (V ι)} {S : Fin T → Set Z}
    {u v : Plan ι Z T} (i : Node T) (hu : u ∈ domain K S) (hv : v ∈ domain K S) :
    cut i u v ∈ domain K S := by
  constructor
  · intro j
    simp only [cut]
    split
    · exact hu.1 j
    exact hv.1 j
  · intro j
    simp only [cut]
    split
    · exact hu.2 j
    exact hv.2 j

theorem cut_self (i : Node T) (a : Plan ι Z T) : cut i a a = a := by
  simp [cut]

theorem cut_right (i : Node T) (w a : Plan ι Z T) : cut i a (cut i w a) = a := by
  ext j <;> simp only [cut] <;> split <;> simp_all

theorem cut_cost (G : Stage ι Z T) (i : Node T) (w a : Plan ι Z T) :
    cost G (cut i w a) = before G i (replace w i (a.1 i)) + cost G a - before G i a := by
  have he : cut i w a = joinAt i (replace w i (a.1 i)) a := by
    apply Prod.ext
    · funext j
      change (if j.val < i.val then w.1 j else a.1 j) =
        (if j.val ≤ i.val then Function.update w.1 i (a.1 i) j else a.1 j)
      by_cases h : j = i
      · subst j; simp
      rw [Function.update_of_ne h]
      have hn : j.val ≠ i.val := fun hh => h (Fin.ext hh)
      simp only [show j.val ≤ i.val ↔ j.val < i.val by omega]
    · rfl
  rw [he,join_cost]
  simp [replace]

theorem cut_before (G : Stage ι Z T) (i : Node T) (w a : Plan ι Z T) (x : V ι)
    (hx : w.1 i = x) :
    before G i (replace (cut i w a) i x) = before G i w := by
  have he (k : Node T) (hk : k.val ≤ i.val) :
      (replace (cut i w a) i x).1 k = w.1 k := by
    by_cases h : k = i
    · subst k; simp [replace,hx]
    have hn : k.val ≠ i.val := fun hh => h (Fin.ext hh)
    simp only [replace,Function.update_of_ne h,cut,if_pos (lt_of_le_of_ne hk hn)]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val < i.val
  · simp only [if_pos hj,entry,he j.castSucc hj.le,he j.succ hj]
    simp only [replace,cut,if_pos hj]
  simp only [if_neg hj]

theorem coupled_at (G : Stage ι Z T) (i : Node T) (a : Plan ι Z T) :
    coupled G i a (a.1 i,a) = before G i a + cost G a := by
  simp [coupled,replace,cut_self]

theorem coupled_min (K : Node T → Set (V ι)) (S : Fin T → Set Z)
    (G : Stage ι Z T) (i : Node T) (a : Plan ι Z T) (ha : a ∈ domain K S)
    (hm : ∀ w ∈ domain K S, cost G a ≤ cost G w) (x : V ι) (hx : x ∈ K i)
    (hp : IsLeast (before G i '' fiber K S i x) (pref K S G i x)) :
    IsLeast ((fun w => coupled G i a (x,w)) '' domain K S) (pref K S G i x + cost G a) := by
  constructor
  · obtain ⟨w,hw,he⟩ := hp.1
    refine ⟨cut i w a,cut_mem i hw.1 ha,?_⟩
    simp only [coupled,cut_right,cut_before G i w a x hw.2,he]
  · rintro _ ⟨w,hw,rfl⟩
    exact add_le_add (hp.2 ⟨_,replace_mem K S w hw i x hx,rfl⟩) (hm _ (cut_mem i ha hw))

end OSG.ChainPoly
