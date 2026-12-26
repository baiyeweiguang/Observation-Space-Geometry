import OSGFull.AntipodeSubdivide
import OSGFull.AntipodeLabel
noncomputable section
namespace OSG.Antipode
variable {A : Type} [AddCommGroup A]

def reflCo (f : Co A) := pull (fun a => -a) f

def fund : List A → Co A → Bit
  | [], f => f []
  | x::l, f => fund l (cone x f + cone (-x) f)

theorem fund_add (l : List A) (f g : Co A) : fund l (f+g) = fund l f + fund l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [fund,fund,fund,cone_add,cone_add,← ih]
    congr 1;abel

theorem fund_zero (l : List A) : fund l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change fund l ((0:Co A)+0) = 0
    rw [add_zero,ih]

theorem fund_δ (l : List A) (f : Co A) : fund l (δ f) = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [fund,δ_cone,δ_cone,add_add_add_comm,show f+f=0 by funext t;exact twice _,
      zero_add,← δ_add,ih]

theorem fund_reflect (l : List A) (f : Co A) : fund l (reflCo f) = fund l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have he (y : A) : cone y (reflCo f) = reflCo (cone (-y) f) := rfl
    rw [fund,he,he,neg_neg,fund_add,ih,ih,add_comm,← fund_add];rfl

def Signed (t l : List A) := List.Forall₂ (fun x y => x=y ∨ x= -y) t l

theorem support (l : List A) (f : Co A) (h : fund l f ≠ 0) :
    ∃ t, Signed t l ∧ f t ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨[],.nil,h⟩
  | cons x l ih =>
    rw [fund] at h
    obtain ⟨t,ht,hv⟩ := ih _ h
    by_cases he : f (x::t) = 0
    · refine ⟨(-x)::t,.cons (Or.inr rfl) ht,?_⟩
      change f (x::t)+f ((-x)::t) ≠ 0 at hv
      rwa [he,zero_add] at hv
    · exact ⟨x::t,.cons (Or.inl rfl) ht,he⟩

structure Natural (T : Co A → Co A) : Prop where
  empty : ∀ f, T f [] = f []
  add : ∀ f g, T (f+g) = T f + T g
  neg : ∀ f, T (reflCo f) = reflCo (T f)
  boundary : ∀ f, T (δ f) = δ (T f)

theorem Natural.comp {T U : Co A → Co A} (ht : Natural T) (hu : Natural U) :
    Natural (T ∘ U) := by
  constructor <;> intros <;> simp only [Function.comp_apply,hu.add,ht.add,hu.empty,
    ht.empty,hu.neg,ht.neg,hu.boundary,ht.boundary]

theorem Natural.subdivision (c : List A → A)
    (hc : ∀ l, c (l.map (fun x => -x)) = -c l) : Natural (sub c) :=
  ⟨sub_empty c,sub_add c,sub_pull c _ hc,sub_δ c⟩

theorem propagate {T : Co A → Co A} (h : Natural T) (x : A) (l : List A)
    (f g : Co A) (he : ∀ t, Signed t (x::l) → T (f + reflCo f + δ g) t = 0) :
    fund (x::l) (T f) = fund l (T g) := by
  have hz : fund l (cone x (T (f + reflCo f + δ g))) = 0 := by
    by_contra hv
    obtain ⟨t,ht,hn⟩ := support _ _ hv
    exact hn (he (x::t) (.cons (Or.inl rfl) ht))
  have hr : cone x (reflCo (T f)) = reflCo (cone (-x) (T f)) := rfl
  rw [h.add,h.add,h.neg,h.boundary,cone_add,cone_add,hr,δ_cone,
    fund_add,fund_add,fund_reflect,fund_add,fund_δ,add_zero,← fund_add] at hz
  exact add_right_cancel (hz.trans (twice _).symm)

end OSG.Antipode
