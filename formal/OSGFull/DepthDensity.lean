import OSGFull.DepthIso
import OSGFull.LocalAnalytic
noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace OSG.DepthRing
variable {B E : Type} [CommRing B] [Fintype E] (p : E → Fin 3 → B)

theorem clear (a : Coord p) :
    ∃ (n : ℕ) (b : B), a * coeff p (denom p)^n = coeff p b := by
  obtain ⟨f,hf⟩ := iso p
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (denom p) (f a)
  exact ⟨n,b,f.injective (by rw [map_mul,map_pow,hf,hf,hb])⟩

def visible (g : B →+* ℝ) := ∀ e, 0 < g (p e 2)

theorem specialize (g : B →+* ℝ) (h : visible p g) :
    ∃ f : Coord p →+* ℝ, ∀ b, f (coeff p b) = g b := by
  apply lift p
  rw [denom,map_prod,IsUnit.prod_iff]
  exact fun e _ => isUnit_iff_ne_zero.mpr (h e).ne'

omit [Fintype E] in
theorem pixel (g : B →+* ℝ) (h : visible p g)
    (f : Coord p →+* ℝ) (hf : ∀ b, f (coeff p b) = g b) (e : E) (i : Fin 2) :
    f (gen p (e,some (some i))) = g (p e i.castSucc) / g (p e 2) := by
  apply (eq_div_iff (h e).ne').mpr
  rw [mul_comm,← hf,← map_mul,pinhole,hf]
  rfl

/-- Clearing the common denominator transfers real density from the
    parameter ring to the graph of the projection. -/
theorem dense_lift {A : Type} (sample : A → B →+* ℝ)
    (hd : ∀ b : B, (∀ x, visible p (sample x) → sample x b = 0) → b = 0)
    (a : Coord p) (ha : ∀ x, visible p (sample x) → ∀ f : Coord p →+* ℝ,
      (∀ b, f (coeff p b) = sample x b) → f a = 0) : a = 0 := by
  obtain ⟨n,b,he⟩ := clear p a
  have hb : b = 0 := by
    apply hd
    intro x hx
    obtain ⟨f,hf⟩ := specialize p _ hx
    rw [← hf,← he,map_mul,ha x hx f hf,zero_mul]
  apply ((unit_product p).pow n).mul_left_inj.mp
  rw [he,hb,map_zero,zero_mul]

variable {A : Type}

def evaluate (R : Subalgebra ℝ (A → ℝ)) (x : A) : R →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) x).comp R.val.toRingHom

theorem positive_density (R : Subalgebra ℝ (A → ℝ)) (q : E → Fin 3 → R)
    (path : A → ℝ → A) (h1 : ∀ x, path x 1 = x)
    (h0 : ∀ x, visible q (evaluate R (path x 0)))
    (ha : ∀ (a : R) (x : A), AnalyticOnNhd ℝ (fun t => (a : A → ℝ) (path x t)) univ)
    (b : R) (hb : ∀ x, visible q (evaluate R x) → evaluate R x b = 0) : b = 0 := by
  apply Subtype.ext
  funext x
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), visible q (evaluate R (path x t)) := by
    unfold visible
    apply eventually_all.mpr
    intro e
    exact (ha (q e 2) x 0 (mem_univ _)).continuousAt.eventually (lt_mem_nhds (h0 x e))
  have he : (fun t => (b : A → ℝ) (path x t)) = (fun _ => 0) :=
    (ha b x).eq_of_eventuallyEq (fun _ _ => analyticAt_const) (hv.mono fun _ ht => hb _ ht)
  have ht := congrFun he 1
  simpa only [h1] using ht

end OSG.DepthRing
