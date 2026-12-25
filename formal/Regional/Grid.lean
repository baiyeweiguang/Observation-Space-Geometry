import Regional.Core

/-! Exact laws at code nodes and a simultaneous bound between nodes. -/
noncomputable section
namespace Regional

variable {B H Q R : Type*}

def code (f : B → H → ℝ) (s : Q → B) (t : R → H) (q : Q) :=
  ⨅ r, f (s q) (t r)

def decode (a p : Q → ℝ) := ⨅ q, a q + p q

theorem grid_contact {a p : Q → ℝ} (ha : NN a) (hp : NN p)
    (u : Q) (hz : p u = 0) (h : ∀ q, a u ≤ a q + p q) :
    decode a p = a u := by
  letI : Nonempty Q := ⟨u⟩
  have hn : NN (fun q => a q + p q) := fun q => add_nonneg (ha q) (hp q)
  exact le_antisymm (by simpa [hz] using trial hn u) (le_ciInf h)

theorem grid_merge {a b p r : Q → ℝ} (ha : NN a) (hb : NN b)
    (hp : NN p) (hr : NN r) (u : Q) (hz : p u=0) (hy : r u=0)
    (h : ∀ q, a u ≤ a q+p q) (g : ∀ q, b u ≤ b q+r q) :
    decode (fun q => a q+b q) (fun q => p q+r q) = decode a p + decode b r := by
  rw [grid_contact ha hp u hz h,grid_contact hb hr u hy g]
  apply grid_contact (fun q => add_nonneg (ha q) (hb q)) (fun q => add_nonneg (hp q) (hr q)) u
  · rw [hz,hy,zero_add]
  intro q
  linarith only [h q,g q]

theorem grid_forget [Nonempty Q] [Nonempty R] [Nonempty H] (a : Q → R → ℝ)
    (p : Q → ℝ) (cost : H → R → ℝ)
    (ha : ∀ q, NN (a q)) (hp : NN p) (hc : ∀ u, NN (cost u))
    (hz : ∀ r, ∃ u, cost u r = 0) :
    (⨅ u, ⨅ z : Q × R, a z.1 z.2 + p z.1 + cost u z.2) =
      decode (fun q => iInf (a q)) p := by
  let f := fun u (z : Q × R) => a z.1 z.2 + p z.1 + cost u z.2
  have hn : ∀ u, NN (f u) :=
    fun u z => add_nonneg (add_nonneg (ha z.1 z.2) (hp z.1)) (hc u z.2)
  have ho : NN (fun u => iInf (f u)) := fun u => trial_nn (hn u)
  let g := fun q => iInf (a q)+p q
  have hg : NN g := fun q => add_nonneg (trial_nn (ha q)) (hp q)
  change (⨅ u, iInf (f u)) = iInf g
  apply le_antisymm
  · apply le_ciInf
    intro q
    unfold g
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro r
    obtain ⟨u,hu⟩ := hz r
    have h : (⨅ v, iInf (f v)) ≤ a q r + p q + cost u r :=
      (trial ho u).trans (trial (hn u) (q,r))
    linarith
  apply le_ciInf
  intro u
  apply le_ciInf
  intro z
  exact (trial hg z.1).trans ((add_le_add (trial (ha z.1) z.2) (le_refl (p z.1))).trans
    (le_add_of_nonneg_right (hc u z.2)))

theorem simultaneous [Nonempty Q] [Nonempty R] [Nonempty H]
    (f : B → H → ℝ) (s : Q → B) (t : R → H) (b : B) (p : Q → ℝ)
    (hf : ∀ x, NN (f x)) (hp : NN p) {e d : ℝ}
    (hl : ∀ q r, f b (t r) ≤ f (s q) (t r) + p q)
    (hu : ∀ u, ∃ q r, f (s q) (t r) ≤ f b u + e ∧ p q ≤ d) :
    iInf (f b) ≤ decode (code f s t) p ∧
       decode (code f s t) p ≤ iInf (f b) + (e+d) := by
  have hn (q : Q) : NN (fun r => f (s q) (t r)) := fun r => hf (s q) (t r)
  have ha : NN (code f s t) := fun q => trial_nn (hn q)
  constructor
  · apply le_ciInf
    intro q
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro r
    exact sub_le_iff_le_add.mpr ((trial (hf b) (t r)).trans (hl q r))
  apply compare (fun q => add_nonneg (ha q) (hp q))
  intro u
  obtain ⟨q,r,h,g⟩ := hu u
  have he : code f s t q ≤ f (s q) (t r) := trial (hn q) r
  exact ⟨q, by linarith⟩

theorem quadratic_cone {x w : ℝ} (hw : 0 < w) (l : ℝ) :
    w*x^2+l^2/(4*w)-l*x = (2*w*x-l)^2/(4*w) := by field_simp; ring

theorem cone_value {x l : ℝ} (hx : 0 < x) (hl : 0 < l) :
    (l/(2*x))*x^2+l^2/(4*(l/(2*x))) = l*x := by
  field_simp
  ring

theorem cone_origin {l e : ℝ} (hl : 0 < l) (he : 0 < e) :
    ∃ w : ℝ, 0 < w ∧ w*0^2+l^2/(4*w) ≤ e := by
  refine ⟨l^2/(4*e), by positivity,?_⟩
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  apply le_of_eq
  field_simp

theorem finite_penalty {l h x : ℝ} (hl : 0 ≤ l) (hh : 0 < h) :
    l*x-l*h/4 ≤ l/h*x^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith only [mul_nonneg hl (sq_nonneg (2*x-h))]

theorem finite_contact {l h x : ℝ} (hl : 0 ≤ l) (hh : 0 < h)
    (hx : x=0 ∨ h ≤ x) : l*x ≤ l/h*x^2 := by
  rcases hx with hx|hx
  · simp [hx]
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hl (hh.le.trans hx))]

end Regional
