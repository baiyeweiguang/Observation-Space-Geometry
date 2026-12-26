import Curvature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped RealInnerProductSpace
noncomputable section
namespace OSG.Radius
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def skew (A : E →ₗ[ℝ] E) := ∀ x, ⟪x,A x⟫ = 0

theorem inverse (A : E →ₗ[ℝ] E) (h : skew A) (t : ℝ) (q : E) :
    ∃ x, x-t • A x=q := by
  let B := LinearMap.id (R := ℝ) (M := E) - t • A
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hb := Curvature.skewNorm A h x t
    change x - t • A x = 0 at hx
    rw [hx,norm_zero] at hb
    exact norm_le_zero_iff.mp hb
  exact (LinearMap.injective_iff_surjective.mp hi) q

def solve (A : E →ₗ[ℝ] E) (h : skew A) (t : ℝ) (q : E) :=
  (inverse A h t q).choose
def cayley (A : E →ₗ[ℝ] E) (h : skew A) (t : ℝ) (q : E) :=
  solve A h (t/2) (q + (t/2) • A q)
def bound (x : ℝ → E) (q v : E) (K : ℝ) :=
  ∀ t : ℝ, ∃ w, x t = q+t • v + t^2 • w ∧ ‖w‖ ≤ K

omit [FiniteDimensional ℝ E] in
theorem init (q v : E) : bound (fun t => q+t • v) q v 0 := fun t => ⟨0,by simp,by simp⟩

omit [FiniteDimensional ℝ E] in
theorem shift {x : ℝ → E} {q v : E} {K : ℝ} (hx : bound x q v K)
    (r h σ : ℝ) (b u : E) (hs : |σ| = 1) :
    bound (fun t => x t + σ • ((r+t*h) • (b+t • u)))
      (q+σ • (r • b)) (v+σ • (r • u+h • b)) (K+|h| *‖u‖) := by
  intro t
  obtain ⟨w,he,hw⟩ := hx t
  refine ⟨w+σ • (h • u),?_,Curvature.addRadius _ _ _ _ hw ?_⟩
  · simp only [he]
    module
  · simp [norm_smul,hs]

omit [FiniteDimensional ℝ E] in
theorem rigid {x : ℝ → E} {q v : E} {K : ℝ} (hx : bound x q v K)
    (U : E →ₗᵢ[ℝ] E) : bound (fun t => U (x t)) (U q) (U v) K := by
  intro t
  obtain ⟨w,he,hw⟩ := hx t
  exact ⟨U w,by simp [he],by simpa using hw⟩

theorem rotate {x : ℝ → E} {q v : E} {K : ℝ} (hx : bound x q v K)
    (A : E →ₗ[ℝ] E) (h : skew A) :
    bound (fun t => cayley A h t (x t)) q (v + A q) (K+‖A (v+(1/2:ℝ) • A q)‖) := by
  intro t
  obtain ⟨w,he,hw⟩ := hx t
  let k := A (v + (1/2:ℝ) • A q)
  let z := solve A h (t/2) k
  let r := cayley A h t w
  have hz : z-(t/2) • A z=k := (inverse A h _ _).choose_spec
  have hr : r-(t/2) • A r=w+(t/2) • A w := (inverse A h _ _).choose_spec
  have hu := (Curvature.resolventBounds A h z k _ hz).1
  have hd := Curvature.cayleyIsometry A h w r _ hr
  refine ⟨r+z,?_,Curvature.addRadius _ _ _ _ (hd.le.trans hw) hu⟩
  let y := cayley A h t (x t)
  have hy : y-(t/2) • A y=x t+(t/2) • A (x t) := (inverse A h _ _).choose_spec
  let a := q+t • (v+A q)+t^2 • (r+z)
  have ha : a-(t/2) • A a=x t+(t/2) • A (x t) := by
    rw [he]
    calc
      _ = q+t • v + t^2 • w + (t/2) • A (q+t • v+t^2 • w) +
          t^2 • ((r-(t/2) • A r)-(w+(t/2) • A w)) +
          t^2 • ((z-(t/2) • A z)-k) := by
        simp only [a,k,map_add,map_smul]
        module
      _ = _ := by rw [hr,hz];simp
  have hn := Curvature.skewNorm A h (y-a) (t/2)
  rw [map_sub,smul_sub,show y-a-((t/2) • A y-(t/2) • A a) =
    (y-(t/2) • A y)-(a-(t/2) • A a) by abel,hy,ha,sub_self,norm_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
end OSG.Radius
