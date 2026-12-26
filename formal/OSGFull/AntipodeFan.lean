import OSGFull.AntipodeIndex
noncomputable section
namespace OSG.Antipode
variable {A : Type} [AddCommGroup A] {d : ℕ}

def OK (a : A → Color d) (l : List A) :=
  compatible (l.map a) ∧ ∀ x ∈ l, a (-x) = opp (a x)

theorem defect (a : A → Color d) (k : ℕ) (l : List A) (h : OK a l) :
    let f := pull a (fan d (k+1))
    let g := pull a (fan d k)
    (f+reflCo f+δ g) l = 0 := by
  have he : (l.map (fun x => -x)).map a = (l.map a).map opp := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left h.2
  simp only [Pi.add_apply,δ_pull,reflCo,pull,he,fan_rule k _ h.1,twice]

def Fine (a : A → Color d) (T : Co A → Co A) (l : List A) :=
  ∀ s : List A, s.Sublist l → ∀ t, Signed t s →
    ∀ f, T f t ≠ 0 → ∃ m, m.length = s.length ∧ OK a m ∧ f m ≠ 0

theorem index_one {T : Co A → Co A} (ht : Natural T) (a : A → Color d)
    (l : List A) (hf : Fine a T l) : fund l (T (pull a (fan d l.length))) = 1 := by
  induction l with
  | nil => rw [fund,ht.empty]; simp [pull,fan]
  | cons x l ih =>
    have e : Fine a T l := fun s hs => hf s (hs.cons _)
    rw [List.length_cons,← ih e]
    refine propagate ht x l _ _ fun t h => ?_
    by_contra hc
    obtain ⟨m,_,hm,hv⟩ := hf _ (List.Sublist.refl _) t h _ hc
    exact hv (defect a _ m hm)

theorem obstruction {T : Co A → Co A} (ht : Natural T) (a : A → Color d)
    (l : List A) (hl : d < l.length) (hf : Fine a T l) : False := by
  obtain ⟨t,h,hv⟩ := support _ _ (show fund l (T (pull a (fan d l.length))) ≠ 0 by
    rw [index_one ht a l hf];exact one_ne_zero)
  obtain ⟨m,hm,hc,hq⟩ := hf _ (List.Sublist.refl _) t h _ hv
  exact hq (fan_top hc.1 (by rw [List.length_map,hm];exact hl) _)
end OSG.Antipode
