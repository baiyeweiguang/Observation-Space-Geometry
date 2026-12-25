import Decision.Path
namespace Decision
noncomputable section
variable {X : Type*} {f g : Game X} {C : (X → ℝ) → Prop}

theorem pin_upper (hf : realized f C) (p : X → ℝ) (hp : C p)
    (x : X) (hz : p x=0) : reply f p≤normal f x := by
  unfold reply normal
  linarith [(hf p hp).1 x]

theorem quadratic_bias {L c r : ℝ} (hc : 0<c) : L*r-c*r^2≤L^2/(4*c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (L-2*c*r)]

theorem pin_lower (hf : realized f C) (p : X → ℝ) (hp : C p)
    (x : X) (L c : ℝ) (hc : 0<c) (d : X → ℝ)
    (hl : ∀ y,f.cost x-f.cost y≤L*d y) (h : ∀ y,c*(d y)^2≤p y) :
    normal f x - reply f p ≤ L^2/(4*c) := by
  obtain ⟨y,hy⟩ := (hf p hp).2
  unfold normal reply
  unfold win at hy
  linarith [h y,hl y,quadratic_bias (L:=L) (r:=d y) hc]

theorem pin_compare (a b u v e t : ℝ) (ha : 0≤a-u ∧ a-u≤e)
    (hb : 0≤b-v ∧ b-v≤e) (h : |u-v|≤t) : |a-b|≤t+e := by
  have := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith

theorem determine (hf : realized f C) (hg : realized g C) (hc : radial C)
    (hb : ∀ p,C p → ∃ M,∀ x y,p x-p y≤M)
    (probes : ∀ x (e : ℝ),0<e → ∃ p,C p ∧ p x=0 ∧
      normal f x-reply f p≤e ∧ normal g x-reply g p≤e)
    (hs : same f g C) (x : X) : normal f x=normal g x := by
  by_contra he
  have ha := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨p,hp,hz,af,ag⟩ := probes x _ (half_pos ha)
  obtain ⟨M,hm⟩ := hb p hp
  have eq := same_reply hf hg hc hs p hp M hm
  have h := pin_compare _ _ _ _ _ 0
    ⟨sub_nonneg.mpr (pin_upper hf p hp x hz),af⟩
    ⟨sub_nonneg.mpr (pin_upper hg p hp x hz),ag⟩ (by rw [eq,sub_self,abs_zero])
  linarith

theorem constant_sufficient (hf : realized f C) (hg : realized g C)
    (h : ∀ x,normal f x=normal g x) : same f g C := by
  intro p hp x
  obtain ⟨y,hy⟩ := (hf p hp).2
  obtain ⟨z,hz⟩ := (hg p hp).2
  unfold win at hy hz ⊢
  unfold normal at h
  constructor <;> intro hx <;>
    linarith [h x,h y,h z,(hf p hp).1 z,(hg p hp).1 y]

theorem bounded_localizer {b L d r : ℝ} (hd : 0≤d) (hb : 0<b)
    (h : b*d^2≤L*d) (hl : 0≤L) (hr : L/b≤r) : d≤r := by
  apply le_trans _ hr
  rw [le_div_iff₀ hb]
  rcases hd.eq_or_lt with k|k
  · rw [← k,zero_mul]; exact hl
  exact le_of_mul_le_mul_right (by nlinarith : d*b*d≤L*d) k

theorem local_linear_test {d t E L : ℝ} (ht : 0<t)
    (h1 : d*t ≤ E+L*t^2/2) (h2 : -d*t ≤ E+L*t^2/2) :
    |d| ≤ E/t + L*t/2 := by
  rw [abs_le]
  have a := (le_div_iff₀ ht).mpr (show (d-L*t/2)*t ≤ E by linarith)
  have b := (le_div_iff₀ ht).mpr (show (-d-L*t/2)*t ≤ E by linarith)
  constructor <;> linarith


theorem descent_necessary {d E L : ℝ} (hl : 0<L)
    (h : d*(d/L)≤E + L*(d/L)^2/2) : d^2≤2*L*E := by
  field_simp at h
  linarith

theorem strong_sufficient {d E m r : ℝ} (hm : 0<m)
    (h : E≤d*r-m*r^2/2) : 2*m*E≤d^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hm.le,sq_nonneg (d-m*r)]

end
end Decision
