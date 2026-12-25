import Decision.Path
namespace Decision
noncomputable section
variable {X Y : Type*} {f g k : Game X} {C : (X → ℝ) → Prop} {t e d : ℝ}

def band (f : Game X) (C : (X → ℝ) → Prop) (t : ℝ) (x : X) :=
  ∃ h, C h ∧ loss f h x<t

def clip (f : Game X) (t : ℝ) (h : X → ℝ) (x : X) := min (loss f h x) t
def close (f g : Game X) (C : (X → ℝ) → Prop) (t e : ℝ) :=
  ∀ h, C h → ∀ x, |clip f t h x-clip g t h x|≤e

theorem close_swap (h : close f g C t e) : close g f C t e := by
  intro p hp x
  rw [abs_sub_comm]
  exact h p hp x

theorem close_triangle (a : close f g C t e) (b : close g k C t d) :
    close f k C t (e+d) := by
  intro p hp x
  exact (abs_sub_le _ (clip g t p x) _).trans (add_le_add (a p hp x) (b p hp x))

theorem clip_loss {a b : ℝ} (h : |a-b|≤e) : |min a t-min b t|≤e := by
  have u := abs_nonneg (a-b)
  rw [abs_le] at h ⊢
  rcases le_total a t with ha|ha <;> rcases le_total b t with hb|hb <;>
    simp only [min_eq_left, min_eq_right, ha,hb] <;> constructor <;> linarith

theorem decision_bound (h : close f g C t e) (he : e<t)
    (p : X → ℝ) (hp : C p) (x : X) (hw : win g p x) : loss f p x≤e := by
  have a := (abs_le.mp (h p hp x)).2
  have b : clip g t p x≤0 := (min_le_left _ _).trans ((win_iff g p x).mp hw).le
  have c : min (loss f p x) t≤e := show clip f t p x≤e by linarith
  exact (min_le_iff.mp c).resolve_right (not_le.mpr he)

theorem exact_choice (hf : realized f C) (hg : realized g C)
    (h : close f g C t 0) (ht : 0<t) : same f g C := by
  intro p hp x
  constructor
  · intro a
    exact (win_iff _ _ _).mpr (le_antisymm
      (decision_bound (close_swap h) ht p hp x a) (loss_pos hg p hp x))
  · intro a
    exact (win_iff _ _ _).mpr (le_antisymm
      (decision_bound h ht p hp x a) (loss_pos hf p hp x))

theorem band_imp (h : close f g C t 0) {x : X} (hx : band f C t x) :
    ∃ p, C p ∧ loss g p x<t ∧ loss f p x=loss g p x := by
  obtain ⟨p,hp,a⟩ := hx
  have b := sub_eq_zero.mp (abs_nonpos_iff.mp (h p hp x))
  unfold clip at b
  rw [min_eq_left a.le] at b
  have c : loss g p x<t := by
    by_contra! z
    rw [min_eq_right z] at b
    exact a.ne b
  exact ⟨p,hp,c,by rwa [min_eq_left c.le] at b⟩

theorem sharp_band (hf : realized f C) (hg : realized g C) (hc : radial C)
    (hb : ∀ p,C p → ∃ M,∀ x y,p x-p y≤M) (ht : 0<t) :
    close f g C t 0 ↔ (∀ x,band f C t x ↔ band g C t x) ∧
      (∀ x,band f C t x → normal f x=normal g x) := by
  constructor
  · intro h
    have s := exact_choice hf hg h ht
    constructor
    · intro x
      constructor
      · intro hx
        obtain ⟨p,hp,a,_⟩ := band_imp h hx
        exact ⟨p,hp,a⟩
      · intro hx
        obtain ⟨p,hp,a,_⟩ := band_imp (close_swap h) hx
        exact ⟨p,hp,a⟩
    · intro x hx
      obtain ⟨p,hp,_,a⟩ := band_imp h hx
      obtain ⟨M,m⟩ := hb p hp
      linarith [response_identity f p x,response_identity g p x,same_reply hf hg hc s p hp M m]
  · rintro ⟨hl,he⟩ p hp x
    obtain ⟨y,hy⟩ := (hf p hp).2
    obtain ⟨z,hz⟩ := (hg p hp).2
    have a := (win_iff f p y).mp hy
    have b := (win_iff g p z).mp hz
    have cy := he y ⟨p,hp,by linarith⟩
    have cz := he z ((hl z).mpr ⟨p,hp,by linarith⟩)
    have r : reply f p=reply g p := by
      linarith [loss_pos hf p hp z,loss_pos hg p hp y,response_identity f p y,
        response_identity g p y,response_identity f p z,response_identity g p z]
    unfold clip
    by_cases h : band f C t x
    · rw [response_identity,response_identity,he x h,r,sub_self,abs_zero]
    · have a' : t≤loss f p x := le_of_not_gt (fun i => h ⟨p,hp,i⟩)
      have b' : t≤loss g p x := le_of_not_gt (fun i => h ((hl x).mpr ⟨p,hp,i⟩))
      rw [min_eq_right a',min_eq_right b',sub_self,abs_zero]

theorem reindex (h : close f g C t e) (a b : Game X) (D : (X → ℝ) → Prop)
    (r : (X → ℝ) → (X → ℝ)) (hr : ∀ p,D p → C (r p))
    (ha : ∀ p,D p → ∀ x,loss a p x=loss f (r p) x)
    (hb : ∀ p,D p → ∀ x,loss b p x=loss g (r p) x) : close a b D t e := by
  intro p hp x
  unfold clip
  rw [ha p hp x,hb p hp x]
  exact h _ (hr p hp) x

theorem min_transfer (u v : Y → ℝ) (i j : Y)
    (a : ∀ y,u i≤u y) (b : ∀ y,v j≤v y)
    (h : ∀ y, |u y-v y|≤e) : |u i-v j|≤e := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h j)).2,a j,b i]

end
end Decision
