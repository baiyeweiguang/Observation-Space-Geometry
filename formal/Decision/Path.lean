import Decision.Choice
namespace Decision
noncomputable section
variable {X : Type*} {f g : Game X} {C : (X → ℝ) → Prop}

def ray (p : X → ℝ) (n j : ℕ) := fun x => (j:ℝ)*p x/n

def radial (C : (X → ℝ) → Prop) := ∀ p,C p → ∀ n j : ℕ,0<n → j≤n → C (ray p n j)

theorem ray_step (p : X → ℝ) (n j : ℕ) (x : X) :
    ray p n (j+1) x = ray p n j x+p x/n := by
  unfold ray
  push_cast
  ring

theorem ray_end (p : X → ℝ) (n : ℕ) (hn : 0<n) : ray p n n=p := by
  funext x
  unfold ray
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem path_estimate (hf : realized f C) (hg : realized g C) (hc : radial C)
    (p : X → ℝ) (hp : C p) (e M : ℝ) (osc : ∀ x y,p x-p y≤M)
    (test : ∀ h,C h → ∀ x,win g h x → loss f h x≤e)
    (n : ℕ) (hn : 0<n) : |reply f p - reply g p| ≤ n*e+M/n := by
  let h := ray p n
  have ok (i : ℕ) (hi : i≤n) : C (h i) := hc p hp n i hn hi
  have exists_w (i : ℕ) : ∃ x, win g (h (min i n)) x :=
    (hg _ (ok _ (min_le_right i n))).2
  choose u hu using exists_w
  have w (i : ℕ) (hi : i≤n) : win g (h i) (u i) := by
    simpa only [min_eq_left hi] using hu i
  let D := fun i => f.val (h i)-g.val (h i)
  have step (i : ℕ) (hi : i<n) :
      |D (i+1)-D i| ≤ e + p (u i)/n-p (u (i+1))/n := by
    have ki := ok i hi.le
    have kj := ok (i+1) hi
    have a := w i hi.le
    have b := w (i+1) hi
    have a1 := test _ ki _ a
    have b1 := test _ kj _ b
    have c := (hf _ ki).1 (u (i+1))
    have d := (hf _ kj).1 (u i)
    have k := (hg _ ki).1 (u (i+1))
    have l := (hg _ kj).1 (u i)
    have s (x : X) : h (i+1) x=h i x+p x/n := ray_step p n i x
    unfold win at a b
    unfold loss at a1 b1
    rw [s] at b b1 d l
    unfold D
    rw [abs_le]
    constructor <;> linarith
  have telesc (i : ℕ) (hi : i≤n) : |D i-D 0| ≤ i*e+p (u 0)/n-p (u i)/n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have w1 := step i hi
      have w2 := ih (by omega)
      push_cast
      linarith [abs_sub_le (D (i+1)) (D i) (D 0)]
  have bound := telesc n le_rfl
  have hz : h 0=0 := by funext x; simp [h,ray]
  have he : h n=p := ray_end p n hn
  unfold D at bound
  rw [he,hz] at bound
  have hb := div_le_div_of_nonneg_right (osc (u 0) (u n)) (by positivity : 0≤(n:ℝ))
  rw [sub_div] at hb
  rw [show reply f p-reply g p = (f.val p-g.val p)-(f.val 0-g.val 0) by unfold reply; ring]
  linarith

theorem vanish (a M : ℝ) (h : ∀ n : ℕ,0<n → |a|≤M/n) : a=0 := by
  by_contra he
  have ha := abs_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (M/|a|) 0)
  have hp : 0<(n:ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hq := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have k := (le_div_iff₀ hp).mp (h n (by exact_mod_cast hp))
  linarith

theorem same_reply (hf : realized f C) (hg : realized g C) (hc : radial C)
    (hs : same f g C) (p : X → ℝ) (hp : C p) (M : ℝ) (osc : ∀ x y,p x-p y≤M) :
    reply f p=reply g p := by
  apply sub_eq_zero.mp
  apply vanish _ M
  intro n hn
  simpa using path_estimate hf hg hc p hp 0 M osc
    (fun h hh x hx => ((win_iff _ _ _).mp ((hs h hh x).mpr hx)).le) n hn

theorem sharp_stat (hf : realized f C) (hg : realized g C) (hc : radial C)
    (hbound : ∀ p,C p → ∃ M,∀ x y,p x-p y≤M) :
    same f g C ↔ (∀ x,live f C x ↔ live g C x) ∧
      (∀ x,live f C x → normal f x=normal g x) := by
  refine ⟨fun hs => ⟨same_live hs,normal_on_live hs ?_⟩,
    fun hs => stat_sufficient hf hg hs.1 hs.2⟩
  intro p hp
  obtain ⟨M,h⟩ := hbound p hp
  exact same_reply hf hg hc hs p hp M h
end
end Decision
