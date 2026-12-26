import OSGFull.AntipodeBoundary
noncomputable section
namespace OSG.Antipode
variable {A : Type}

def subAux (c : List A → A) : ℕ → Co A → Co A
  | 0,f,_ => f []
  | k+1,f,l => δ (subAux c k (cone (c l) f)) l

def sub (c : List A → A) (f : Co A) : Co A := fun l => subAux c l.length f l

theorem sub_empty (c : List A → A) (f : Co A) : sub c f [] = f [] := rfl

theorem sub_eq (c : List A → A) (f : Co A) (l : List A) (hl : l ≠ []) :
    sub c f l = δ (sub c (cone (c l) f)) l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x l =>
    change δ (subAux c l.length (cone (c (x::l)) f)) (x::l) = _
    exact δ_local _ _ _ fun t _ ht => by
      unfold sub;rw [show t.length=l.length from Nat.succ.inj ht]

theorem sub_add (c : List A → A) (f g : Co A) :
    sub c (f+g) = sub c f + sub c g := by
  have h (k : ℕ) (u v : Co A) : subAux c k (u+v) = subAux c k u + subAux c k v := by
    induction k generalizing u v with
    | zero => rfl
    | succ k ih =>
      funext l
      simp only [subAux,cone_add,ih,δ_add,Pi.add_apply]
  funext l
  simp only [sub,h,Pi.add_apply]

theorem sub_pull (c : List A → A) (v : A → A) (he : ∀ l, c (l.map v) = v (c l))
    (f : Co A) : sub c (pull v f) = pull v (sub c f) := by
  have h (k : ℕ) (g : Co A) : subAux c k (pull v g) = pull v (subAux c k g) := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      funext l
      rw [subAux,show cone (c l) (pull v g) = pull v (cone (v (c l)) g) from rfl,ih,δ_pull]
      simp only [pull,subAux,he]
  funext l
  change subAux c l.length (pull v f) l = subAux c (l.map v).length f (l.map v)
  rw [h,List.length_map];rfl

theorem lengthInd {P : List A → Prop} (l : List A)
    (h : ∀ l : List A, (∀ s : List A, s.length < l.length → P s) → P l) : P l := by
  induction e : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    exact h l (fun s hs => ih s.length (hs.trans_eq e) s rfl)

theorem sub_δ (c : List A → A) (f : Co A) : sub c (δ f) = δ (sub c f) := by
  funext l
  induction l using lengthInd generalizing f with
  | h l ih =>
    by_cases hl : l = []
    · subst l; rfl
    rw [sub_eq c _ l hl,δ_cone,sub_add,δ_add,Pi.add_apply]
    have he : δ (sub c (δ (cone (c l) f))) l = δ (δ (sub c (cone (c l) f))) l :=
      δ_local _ _ l fun t _ ht => ih t (by omega) _
    rw [he,δ_square,add_zero]

inductive Flag (c : List A → A) : List A → List A → Prop where
  | nil : Flag c [] []
  | step {l s t} : s ⊆ l → s.length+1=l.length → Flag c s t → Flag c l (c l :: t)

theorem sub_support (c : List A → A) (f : Co A) (l : List A) (hn : sub c f l ≠ 0) :
    ∃ t, Flag c l t ∧ f t ≠ 0 := by
  induction l using lengthInd generalizing f with
  | h l ih =>
    by_cases hl : l = []
    · subst l;exact ⟨[],.nil,hn⟩
    rw [sub_eq _ _ _ hl] at hn
    obtain ⟨s,hs,he,hv⟩ := δ_support _ _ hn
    obtain ⟨t,ht,hg⟩ := ih s (by omega) _ hv
    exact ⟨_,.step hs he ht,hg⟩

theorem Flag.length {c : List A → A} {l t : List A} (h : Flag c l t) :
    t.length = l.length := by
  induction h with
  | nil => rfl
  | step _ h _ ih => rw [List.length_cons,ih,h]
end OSG.Antipode
