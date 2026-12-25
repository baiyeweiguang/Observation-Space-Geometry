import Observable.Access
namespace Observable
noncomputable section
variable {X P Q Y U V Z T : Type*}

def belowAt (t : Z → T) (u : T) (f : Z → ℝ) (l : ℝ) :=
  ∀ z,t z=u → l≤f z

def message (q : X → Q) (F : X → ℝ) (m : Q → ℝ) :=
  (∀ x,m (q x)≤F x) ∧ ∀ x l,belowAt q (q x) F l → l≤m (q x)

def upperAt (p : X → P) (d : X → ℝ) (a : P → ℝ) :=
  (∀ x,d x≤a (p x)) ∧ ∀ x b,(∀ y,p y=p x → d y≤b) → a (p x)≤b

def transport (s : Z → X) (q : X → Q) (k : Z → U) (t : Z → T) :=
  ∀ z x,q x=q (s z) → ∃ w,s w=x ∧ k w=k z ∧ t w=t z

theorem sandwich_lift {p : X → P} {q : X → Q} {f a : P → ℝ} {m : Q → ℝ}
    (hm : message q (f ∘ p) m) (ha : upperAt p (m ∘ q) a) (x : X) :
    m (q x) ≤ a (p x) ∧ a (p x) ≤ f (p x) := by
  refine ⟨ha.1 x,ha.2 x _ ?_⟩
  intro y h
  exact (hm.1 y).trans (by simp [h])

theorem lifted_message {p : X → P} {q : X → Q} {f a : P → ℝ} {m : Q → ℝ}
    (hm : message q (f ∘ p) m) (ha : upperAt p (m ∘ q) a) :
    message q (a ∘ p) m := by
  refine ⟨fun x => (sandwich_lift hm ha x).1,?_⟩
  intro x l hl
  exact hm.2 x l (fun y hy => (hl y hy).trans (sandwich_lift hm ha y).2)

theorem one_replacement {p : X → P} {q : X → Q} {f a : P → ℝ} {m : Q → ℝ}
    {s : Z → X} {k : Z → U} {t : Z → T}
    (hm : message q (f ∘ p) m) (ha : upperAt p (m ∘ q) a)
    (h : transport s q k t) (b : U → ℝ) (u : T) (l : ℝ) :
    belowAt t u (fun z => f (p (s z))+b (k z)) l ↔
    belowAt t u (fun z => a (p (s z))+b (k z)) l := by
  constructor
  · intro low z hz
    have e : l-b (k z)≤m (q (s z)) := by
      apply hm.2
      intro x hx
      obtain ⟨w,sw,kw,tw⟩ := h z x hx
      have c : l≤f (p (s w))+b (k w) := low w (tw.trans hz)
      rw [sw,kw] at c
      exact sub_le_iff_le_add.mpr c
    exact sub_le_iff_le_add.mp (e.trans (sandwich_lift hm ha (s z)).1)
  · intro low z hz
    exact (low z hz).trans (add_le_add_left (sandwich_lift hm ha (s z)).2 _)

theorem envelope_merge {p : X → P} {q : X → Q} {f a : P → ℝ} {m : Q → ℝ}
    {r : Y → U} {v : Y → V} {g b : U → ℝ} {n : V → ℝ}
    {s : Z → X} {j : Z → Y} {t : Z → T}
    (hm : message q (f ∘ p) m) (ha : upperAt p (m ∘ q) a)
    (hn : message v (g ∘ r) n) (hb : upperAt r (n ∘ v) b)
    (h : transport s q (r ∘ j) t) (k : transport j v (p ∘ s) t) (u : T) (l : ℝ) :
    belowAt t u (fun z => f (p (s z))+g (r (j z))) l ↔
    belowAt t u (fun z => a (p (s z))+b (r (j z))) l := by
  have left := one_replacement hm ha h g u l
  have right := one_replacement hn hb k a u l
  simp only [Function.comp_apply] at left right
  rw [left]
  simpa only [add_comm] using right

theorem mandatory_tie {p : X → P} {q : X → Q} {f : P → ℝ} {m : Q → ℝ}
    {s : Z → X} {k : Z → U} {t : Z → T}
    (hm : message q (f ∘ p) m) (h : transport s q k t) (b : U → ℝ)
    (z : Z) (opt : ∀ w,t w=t z → f (p (s z))+b (k z)≤f (p (s w))+b (k w)) :
    f (p (s z))=m (q (s z)) := by
  refine le_antisymm (hm.2 (s z) _ ?_) (hm.1 _)
  intro x hx
  obtain ⟨w,sw,kw,tw⟩ := h z x hx
  have c := opt w tw
  rw [sw,kw] at c
  exact le_of_add_le_add_right c

theorem upper_stable {p : X → P} {d e : X → ℝ} {a b : P → ℝ}
    (ha : upperAt p d a) (hb : upperAt p e b) (eps : ℝ)
    (h : ∀ y,d y≤e y+eps) (x : X) : a (p x)≤b (p x)+eps := by
  apply ha.2
  intro y hy
  rw [← hy]
  exact (h y).trans (add_le_add_left (hb.1 y) _)

end
end Observable
