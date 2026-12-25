import Observable.Access
namespace Observable
noncomputable section
variable {X Y Z T : Type*}

def profile (p : X → Y) (f : X → ℝ) (v : Y → ℝ) :=
  ∀ y, (∀ x,p x=y → v y≤f x) ∧ ∃ x,p x=y ∧ f x=v y

def argbest (f : X → ℝ) (x : X) := ∀ z, f x≤f z

theorem profile_chain {p : X → Y} {q : Y → Z}
    {f : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}
    (hp : profile p f v) (hq : profile q v w) : profile (q ∘ p) f w := by
  intro z
  constructor
  · intro x hx
    exact ((hq z).1 (p x) hx).trans ((hp (p x)).1 x rfl)
  · obtain ⟨y,hy,a⟩ := (hq z).2
    obtain ⟨x,hx,b⟩ := (hp y).2
    exact ⟨x,by simp [hx,hy],b.trans a⟩

theorem best_lift {p : X → Y} {f : X → ℝ} {v : Y → ℝ}
    (hp : profile p f v) (h : Y → ℝ) (x : X) :
    argbest (fun z => f z+h (p z)) x ↔
    argbest (fun t => v t+h t) (p x) ∧ f x=v (p x) := by
  constructor
  · intro hx
    have a : f x=v (p x) := by
      obtain ⟨z,pz,fz⟩ := (hp (p x)).2
      have k : f x+h (p x)≤f z+h (p z) := hx z
      rw [pz,fz] at k
      exact le_antisymm (by linarith) ((hp _).1 x rfl)
    refine ⟨?_,a⟩
    intro t
    obtain ⟨z,pz,fz⟩ := (hp t).2
    have k : f x+h (p x)≤f z+h (p z) := hx z
    rwa [a,pz,fz] at k
  · rintro ⟨hx,a⟩ z
    have k : v (p x)+h (p x)≤v (p z)+h (p z) := hx (p z)
    change f x+h (p x)≤f z+h (p z)
    linarith [(hp _).1 z rfl]

theorem compatible_join {p : X → Y} {q : X → Z} {r : X → T}
    {f g : X → ℝ} {a : Y → ℝ} {b : Z → ℝ} {m : T → ℝ}
    (hf : profile p f a) (hg : profile q g b)
    (low : ∀ x,m (r x)≤a (p x)+b (q x))
    (realize : ∀ t,∃ x,r x=t ∧ m t=a (p x)+b (q x) ∧
       f x=a (p x) ∧ g x=b (q x)) :
    profile r (fun x => f x+g x) m := by
  intro t
  constructor
  · rintro x rfl
    exact (low x).trans (add_le_add ((hf _).1 x rfl) ((hg _).1 x rfl))
  · obtain ⟨x,hx,k,u,v⟩ := realize t
    exact ⟨x,hx,by simp only [k,u,v]⟩

theorem no_loss_iff {p : X → Y} {f g : X → ℝ} {a b m : Y → ℝ}
    (hf : profile p f a) (hg : profile p g b)
    (hm : profile p (fun x => f x+g x) m) (y : Y) :
    m y=a y+b y ↔ ∃ x,p x=y ∧ f x=a y ∧ g x=b y := by
  obtain ⟨z,hz,t⟩ := (hm y).2
  change f z+g z=m y at t
  have aa := (hf y).1 z hz
  have bb := (hg y).1 z hz
  constructor
  · intro k
    exact ⟨z,hz,by linarith,by linarith⟩
  · rintro ⟨x,hx,u,v⟩
    have w : m y≤f x+g x := (hm y).1 x hx
    linarith

theorem triangle_closure {a b c x y z : ℝ}
    (hx : a=x-y) (hy : b=y-z) (hz : c=x-z) : a+b=c := by linarith

theorem collapsed_path {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0<a/(a+b) ∧ a/(a+b)<1 := by
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

end
end Observable
