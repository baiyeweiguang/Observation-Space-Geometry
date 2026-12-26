import OSGFull.WidthRate
import Mathlib.Data.ZMod.Basic
noncomputable section
namespace OSG.Antipode

abbrev Bit := ZMod 2
abbrev Co (A : Type) := List A → Bit
variable {A B : Type}

theorem twice (x : Bit) : x+x=0 := by
  have h : (2:Bit) = 0 := by simpa using CharP.cast_eq_zero Bit 2
  rw [← two_mul,h,zero_mul]

def cone (x : A) (f : Co A) : Co A := fun l => f (x::l)

def δ (f : Co A) : Co A
  | [] => 0
  | x::l => f l + δ (cone x f) l

theorem cone_add (x : A) (f g : Co A) : cone x (f+g) = cone x f + cone x g := rfl

theorem δ_add (f g : Co A) : δ (f+g) = δ f + δ g := by
  funext l
  induction l generalizing f g with
  | nil => simp [δ]
  | cons x l ih =>
    rw [δ,cone_add,ih];simp only [Pi.add_apply,δ];abel

theorem δ_cone (x : A) (f : Co A) : cone x (δ f) = f + δ (cone x f) := by
  funext l;exact δ.eq_2 f x l

theorem δ_square (f : Co A) (l : List A) : δ (δ f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [δ,δ_cone,δ_add,Pi.add_apply,ih,add_zero,twice]

theorem δ_zero : δ (0:Co A) = 0 := by
  funext l; induction l with
  | nil => rfl
  | cons x l ih => change (0:Bit) + δ (0:Co A) l = 0;rw [ih];rfl

def pull (v : A → B) (f : Co B) : Co A := fun l => f (l.map v)
theorem δ_pull (v : A → B) (f : Co B) : δ (pull v f) = pull v (δ f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [δ,show cone x (pull v f) = pull v (cone (v x) f) from rfl,ih]
    simp only [pull,List.map_cons,δ]

theorem δ_support (f : Co A) (l : List A) (h : δ f l ≠ 0) :
    ∃ t : List A, t ⊆ l ∧ t.length+1=l.length ∧ f t ≠ 0 := by
  induction l generalizing f with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    by_cases hf : f l = 0
    · rw [δ,hf,zero_add] at h
      obtain ⟨t,ht,he,hv⟩ := ih _ h
      exact ⟨x::t,List.cons_subset_cons _ ht,by simp [he],hv⟩
    · exact ⟨l,List.subset_cons_of_subset x (List.Subset.refl _),rfl,hf⟩

theorem δ_local (f g : Co A) (l : List A)
    (h : ∀ t : List A, t ⊆ l → t.length+1=l.length → f t = g t) :
    δ f l = δ g l := by
  have he : δ (f+g) l = 0 := by
    by_contra hx
    obtain ⟨t,ht,hl,hn⟩ := δ_support _ _ hx
    exact hn (by rw [Pi.add_apply,h t ht hl,twice])
  rw [δ_add,Pi.add_apply] at he
  exact add_right_cancel (he.trans (twice _).symm)

def Sym (f : Co A) := ∀ {l m : List A}, l.Perm m → f l = f m
def Alt (f : Co A) := ∀ l, ¬l.Nodup → f l = 0

theorem Sym.coned {f : Co A} (h : Sym f) (x : A) : Sym (cone x f) :=
  fun he => h (he.cons x)

theorem Sym.boundary {f : Co A} (h : Sym f) : Sym (δ f) := by
  intro l m e
  induction e generalizing f with
  | nil => rfl
  | cons x _ ih => rw [δ,δ,h (by assumption),ih (h.coned x)]
  | swap x y l =>
    have hc : cone x (cone y f) = cone y (cone x f) :=
      funext fun _ => h (.swap _ _ _)
    simp only [δ,hc]
    unfold cone
    abel
  | trans _ _ h₁ h₂ => exact (h₁ h).trans (h₂ h)

theorem Alt.coned {f : Co A} (h : Alt f) (x : A) : Alt (cone x f) :=
  fun l hl => h (x::l) (fun hh => hl (List.nodup_cons.mp hh).2)

theorem Alt.boundary {f : Co A} (h : Alt f) (hs : Sym f) : Alt (δ f) := by
  classical
  intro l hl
  induction l generalizing f with
  | nil => exact (hl .nil).elim
  | cons x l ih =>
    by_cases hx : x ∈ l
    · have hc : cone x (cone x f) = 0 := by
        funext m
        exact h _ (by simp)
      rw [hs.boundary ((List.perm_cons_erase hx).cons x),δ,δ,hc,δ_zero]
      change f _ + (f _ + 0) = 0
      rw [add_zero,twice]
    · have ht : ¬l.Nodup := fun hh => hl (List.nodup_cons.mpr ⟨hx,hh⟩)
      rw [δ,h l ht,ih (h.coned x) (hs.coned x) ht,add_zero]

end OSG.Antipode
