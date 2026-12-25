import Decision.Choice
namespace Decision
noncomputable section
open Finset
variable {X I : Type*}

def sandwich (a b : ℝ) (f g : X → ℝ) := ∀ x,a*f x≤g x ∧ g x≤b*f x

theorem relative_merge {a b : ℝ} {f g u v : X → ℝ}
    (h : sandwich a b f g) (k : sandwich a b u v) :
    sandwich a b (fun x => f x+u x) (fun x => g x+v x) := by
  intro x
  constructor <;> linarith [h x,k x]

theorem relative_exact {a b : ℝ} (ha : a≤1) (hb : 1≤b) (h : X → ℝ) (hn : ∀ x,0≤h x) :
    sandwich a b h h := by
  intro x
  constructor <;> nlinarith [hn x]

theorem relative_sum [Fintype I] {a b : ℝ} {f g : I → X → ℝ}
    (h : ∀ i,sandwich a b (f i) (g i)) :
    sandwich a b (fun x => ∑ i,f i x) (fun x => ∑ i,g i x) := by
  intro x
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (h i x).1,sum_le_sum fun i _ => (h i x).2⟩

theorem relative_hide {Y : Type*} {a b : ℝ} (ha : 0≤a)
    {f g : X × Y → ℝ} {u v : X → ℝ} (h : sandwich a b f g)
    (lo : ∀ x y,u x≤f (x,y) ∧ v x≤g (x,y))
    (hf : ∀ x,∃ y,f (x,y)=u x) (hg : ∀ x,∃ y,g (x,y)=v x) :
    sandwich a b u v := by
  intro x
  obtain ⟨y,hy⟩ := hf x
  obtain ⟨z,hz⟩ := hg x
  constructor
  · exact (mul_le_mul_of_nonneg_left (lo x z).1 ha).trans ((h (x,z)).1.trans hz.le)
  · exact (lo x y).2.trans ((h (x,y)).2.trans (by rw [hy]))

theorem ratio_regret {a b : ℝ} {f g : X → ℝ} (ha : 0<a) (h : sandwich a b f g)
    (x y : X) (e : ℝ) (he : g y≤g x+e) : f y≤(b*f x+e)/a := by
  rw [le_div_iff₀ ha]
  linarith [(h y).1,(h x).2]

theorem zero_preserved {a b : ℝ} {f g : X → ℝ} (ha : 0<a) (h : sandwich a b f g)
    (x : X) (hf : 0≤f x) : g x=0 ↔ f x=0 := by
  constructor
  · intro hz
    have t := (h x).1
    nlinarith
  · intro hz
    have := h x
    rw [hz] at this
    linarith

theorem radius {α η σ d r t : ℝ} (hs : d*r<σ)
    (h : σ*t-η≤(1+α+d*t)*r) : t≤(η+(1+α)*r)/(σ-d*r) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem positive_depth {α d t R z : ℝ} (hd : 0≤d) (ht : t≤R)
    (h : |z-1|≤α+d*t) (hm : α+d*R<1) :
    0<z ∧ 1-(α+d*R)≤z ∧ z≤1+(α+d*R) := by
  have he := abs_le.mp h
  have hk := mul_le_mul_of_nonneg_left ht hd
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem depth_weight {z δ u : ℝ} (hl : 1-δ≤z) (hh : z≤1+δ)
    (h : δ<1) (hu : 0≤u) : (1-δ)^2*u≤z^2*u ∧ z^2*u≤(1+δ)^2*u := by
  have hp : 0≤1-δ := by linarith
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hl 2) hu,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp.trans hl) hh 2) hu⟩

theorem two_witnesses {a b F Q g z : ℝ} (ha : 0≤a) (h1 : F≤g)
    (h2 : a*g≤Q) (h3 : Q≤z) (h4 : z≤b*F) : a*F≤Q ∧ Q≤b*F :=
  ⟨(mul_le_mul_of_nonneg_left h1 ha).trans h2,h3.trans h4⟩

theorem determinant_scale {a b l u t F Q : ℝ} (hf : 0≤F) (ha : 0≤a)
    (hl : 0≤l) (h : a*F≤Q ∧ Q≤b*F) (k : l≤t ∧ t≤u) :
    l*a*F≤t*Q ∧ t*Q≤u*b*F := by
  rw [mul_assoc,mul_assoc u]
  have hq := (mul_nonneg ha hf).trans h.1
  exact ⟨(mul_le_mul_of_nonneg_left h.1 hl).trans
      (mul_le_mul_of_nonneg_right k.1 hq),
    (mul_le_mul_of_nonneg_right k.2 hq).trans (mul_le_mul_of_nonneg_left h.2 ((hl.trans k.1).trans k.2))⟩

end
end Decision
