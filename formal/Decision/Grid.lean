import Decision.Choice
namespace Decision
noncomputable section
variable {X : Type*}

theorem tangent_loss {opt x c h p : ℝ} (ha : x≤opt+p+c*h^2) (hb : p≤0) :
    x≤opt+c*h^2 := by linarith

theorem zero_slope {a : ℝ} (h : 0≤a) (g : 0≤ -a) : a=0 := by linarith

theorem merge_witness {pa pb ca cb : ℝ} (a : pa≤ca) (b : pb≤cb) :
    pa+pb≤ca+cb := add_le_add a b

theorem hide_witness {p : X → ℝ} {u a : ℝ} (x : X)
    (h : ∀ y,u≤p y) (hx : p x≤a) : u≤a := (h x).trans hx

def survives (p h : X → ℝ) (e : ℝ) (x : X) :=
  ∀ y,p x+h x≤p y+h y+e

theorem rounded_survives (p h : X → ℝ) (x : X) (opt inside outside e : ℝ)
    (a : p x≤inside) (b : h x≤outside) (c : inside+outside≤opt+e)
    (d : ∀ y,opt≤p y+h y) : survives p h e x := by
  intro y
  linarith [d y]

theorem net_survives {p h g : X → ℝ} {e r : ℝ} {x : X} (h1 : survives p h e x)
    (h2 : ∀ a b,g a-h a-(g b-h b)≤r) : survives p g (e+r) x := by
  intro y
  linarith [h1 y,h2 x y]

theorem screen {p h : X → ℝ} {e b : ℝ} {x : X} (h1 : survives p h e x)
    (h2 : ∀ a c,h a-h c≤b) : ∀ y,p x≤p y+b+e := by
  intro y
  linarith [h1 y,h2 y x]

theorem true_band {p h F : X → ℝ} {v e r : ℝ} {x : X}
    (h1 : survives p h (e+r) x) (h2 : F x≤p x)
    (h3 : ∃ y,p y+h y≤v+e) : F x+h x-v≤2*e+r := by
  obtain ⟨y,a⟩ := h3
  linarith [h1 y]

theorem root_guarantee {cost p : X → ℝ} (x : X) (opt e r : ℝ)
    (h : ∃ y,p y≤opt+e) (hx : ∀ y,p x≤p y+r) (hf : cost x≤p x) :
    cost x-opt≤e+r := by
  obtain ⟨y,a⟩ := h
  linarith [hx y]

theorem growth_tube {μ z e r : ℝ} (hμ : 0<μ)
    (hg : μ*z^2≤2*e+r) : z^2≤(2*e+r)/μ := by
  rw [le_div_iff₀ hμ,mul_comm]
  exact hg

end
end Decision
