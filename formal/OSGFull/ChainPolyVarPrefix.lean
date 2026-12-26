import OSGFull.ChainPolyVarDual
open Finset
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type}
variable (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j)) (L : Stage ι Z)

def before (i : Node T) (w : Plan ι Z) :=
  ∑ j : Fin T, if j.val < i.val then entry L w j else 0

def fiber (i : Node T) (x : V (ι i)) := domain K S ∩ {w | w.1 i = x}
def pref : Prices ι := fun i x => sInf (before L i '' fiber K S i x)

theorem initial (w : Plan ι Z) : before L 0 w = 0 := by simp [before]

theorem terminal (w : Plan ι Z) : before L (Fin.last T) w = cost L w := by
  simp [before,cost]

def replace (w : Plan ι Z) (i : Node T) (x : V (ι i)) : Plan ι Z :=
  (Function.update w.1 i x,w.2)

theorem replace_mem (w : Plan ι Z) (hw : w ∈ domain K S) (i : Node T) (x : V (ι i))
    (hx : x ∈ K i) : replace w i x ∈ fiber K S i x := by
  refine ⟨⟨fun j => ?_,hw.2⟩,?_⟩
  · by_cases e : j = i
    · subst j;simpa [replace] using hx
    · simpa [replace,e] using hw.1 j
  · change Function.update w.1 i x i = x
    exact Function.update_self _ _ _

def splice (w : Plan ι Z) (i : Fin T) (y : V (ι i.succ)) (z : Z i) : Plan ι Z :=
  (Function.update w.1 i.succ y,Function.update w.2 i z)

theorem splice_mem (w : Plan ι Z) (hw : w ∈ domain K S) (i : Fin T)
    (y : V (ι i.succ)) (hy : y ∈ K i.succ) (z : Z i) (hz : z ∈ S i) :
    splice w i y z ∈ fiber K S i.succ y := by
  have h := replace_mem K S w hw i.succ y hy
  refine ⟨⟨h.1.1,fun j => ?_⟩,h.2⟩
  by_cases e : j = i
  · subst j;simpa [splice] using hz
  · simpa [splice,e] using hw.2 j

theorem advance (w : Plan ι Z) (i : Fin T) (y : V (ι i.succ)) (z : Z i) :
    before L i.succ (splice w i y z) =
    before L i.castSucc w + L i (w.1 i.castSucc) y z := by
  have h (j : Fin T) :
      (if j.val < i.succ.val then entry L (splice w i y z) j else 0) =
      (if j.val < i.castSucc.val then entry L w j else 0) +
      (if j = i then L i (w.1 i.castSucc) y z else 0) := by
    have hi : i.castSucc ≠ i.succ := by intro ee; have := congrArg Fin.val ee; simp at this
    by_cases e : j = i
    · subst j; simp [entry,splice,hi]
    by_cases hlt : j.val < i.val
    · have h₁ : j.castSucc ≠ i.succ := by intro ee; have := congrArg Fin.val ee; simp at this; omega
      have h₂ : j.succ ≠ i.succ := by simp [e]
      simp [entry,splice,e,h₁,h₂,hlt,show j.val < i.val + 1 by omega]
    simp [hlt,show ¬j.val < i.val + 1 by omega,e]
  simp only [before,h,sum_add_distrib]
  simp

variable [∀ j, MetricSpace (Z j)]
variable (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
variable (hc : ∀ i, ContinuousOn (fun w => entry L w i) (domain K S))
variable (a : Plan ι Z) (ha : a ∈ domain K S)

include hc in
theorem before_continuous (i : Node T) : ContinuousOn (before L i) (domain K S) := by
  apply continuousOn_finset_sum
  intro j _
  by_cases h : j.val < i.val
  · simp only [if_pos h]; exact hc j
  · simp only [if_neg h]; exact continuousOn_const

include hK hS hc ha
theorem prefix_min (i : Node T) (x : V (ι i)) (hx : x ∈ K i) :
    IsLeast (before L i '' fiber K S i x) (pref K S L i x) := by
  have hD : IsCompact (domain K S) :=
    (isCompact_pi_infinite hK).prod (isCompact_pi_infinite hS)
  have hF : IsCompact (fiber K S i x) :=
    hD.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨w,hw,hm⟩ := hF.exists_isMinOn ⟨_,replace_mem K S a ha i x hx⟩
    ((before_continuous K S L hc i).mono Set.inter_subset_left)
  have h : IsLeast (before L i '' fiber K S i x) (before L i w) := by
    refine ⟨Set.mem_image_of_mem _ hw,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm hu
  rwa [pref,h.csInf_eq]

theorem bellman (i : Fin T) (x : V (ι i.castSucc)) (hx : x ∈ K i.castSucc)
    (y : V (ι i.succ)) (hy : y ∈ K i.succ) (z : Z i) (hz : z ∈ S i) :
    pref K S L i.succ y ≤ pref K S L i.castSucc x + L i x y z := by
  obtain ⟨w,hw,he⟩ := (prefix_min K S L hK hS hc a ha i.castSucc x hx).1
  apply (prefix_min K S L hK hS hc a ha i.succ y hy).2
  refine ⟨_,splice_mem K S w hw.1 i y hy z hz,?_⟩
  rw [advance,he,show w.1 i.castSucc = x from hw.2]

end OSG.ChainPolyVar
