import OSGPath.Dynamics
import OSGPath.Branch
import OSGPath.Query

noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
abbrev X (n : Type) := n → ℝ
def row (f : X n → ℝ) (x : X n) (i : n) :=
  fderiv ℝ f x (Pi.single i 1)
def J (f : X n → X m) (x : X n) : Matrix m n ℝ :=
  Matrix.of fun j => row (fun z => f z j) x
def K (f : X n → X m) (x : X n) (j : m) : Matrix n n ℝ :=
  Matrix.of fun i => row (fun z => J f z j i) x
def G (f : X n → X m) (y v : X m) (p : ℝ × X n) : X n :=
  (J f p.2)ᵀ *ᵥ (fun j => f p.2 j - (y j + p.1 * v j))
def A (f : X n → X m) (y v : X m) (p : ℝ × X n) : Matrix n n ℝ :=
  Path.hessian (J f p.2) (K f p.2) (fun j => f p.2 j - (y j + p.1 * v j))
def b (f : X n → X m) (v : X m) (x : X n) := (J f x)ᵀ *ᵥ v

theorem row_dot (f : X n → ℝ) (x d : X n) :
    row f x ⬝ᵥ d = fderiv ℝ f x d := by
  have h : ∑ i, d i • (Pi.single i (1:ℝ) : X n) = d := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have e := congrArg (fderiv ℝ f x) h
  simp only [map_sum,map_smul,smul_eq_mul] at e
  rw [dotProduct_comm]
  exact e

variable {f : X n → X m} {a : ℝ × X n}
theorem smoothJ (hf : ContDiffAt ℝ 4 f a.2) (j : m) (i : n) :
    ContDiffAt ℝ 3 (fun z => J f z j i) a.2 := by
  have h : ContDiffAt ℝ 4 (fun z => f z j) a.2 := contDiffAt_pi.mp hf j
  exact (h.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const

theorem smoothG (hf : ContDiffAt ℝ 4 f a.2) (y v : X m) :
    ContDiffAt ℝ 3 (G f y v) a := by
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ 3 (fun p : ℝ × X n => ∑ j, J f p.2 j i *
    (f p.2 j - (y j + p.1 * v j))) a
  apply ContDiffAt.sum
  intro j _
  exact ((smoothJ (a := a) hf j i).comp a contDiffAt_snd).mul
    ((((contDiffAt_pi.mp hf j).of_le (show (3:WithTop ℕ∞) ≤ 4 by norm_num)).comp a
      contDiffAt_snd).sub (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)))

theorem chains {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 4 f (x t)) (hx : HasDerivAt x d t) :
    (∀ j, HasDerivAt (fun u => f (x u) j) ((J f (x t) *ᵥ d) j) t) ∧
    (∀ j i, HasDerivAt (fun u => J f (x u) j i) ((K f (x t) j *ᵥ d) i) t) := by
  constructor
  · intro j
    change HasDerivAt _ (row (fun z => f z j) (x t) ⬝ᵥ d) _
    rw [row_dot]
    exact ((contDiffAt_pi.mp hf j).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  · intro j i
    change HasDerivAt _ (row (fun z => J f z j i) (x t) ⬝ᵥ d) _
    rw [row_dot]
    exact ((smoothJ (a := (t,x t)) hf j i).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx

theorem law {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 4 f (x t)) (hx : HasDerivAt x d t) (y v : X m) (i : n) :
    HasDerivAt (fun u => G f y v (u,x u) i)
      ((A f y v (t,x t) *ᵥ d) i - b f v (x t) i) t := by
  obtain ⟨hz,hJ⟩ := chains hf hx
  exact Path.dynamics (fun u => J f (x u)) (f ∘ x) y v (K f (x t)) t d hz hJ i

theorem fullDerivative (hf : ContDiffAt ℝ 4 f a.2) (y v : X m) (d : X n) :
    fderiv ℝ (G f y v) a (1,d) = A f y v a *ᵥ d - b f v a.2 := by
  let x := fun u : ℝ => a.2 + (u-a.1) • d
  have hx : HasDerivAt x d a.1 := by
    simpa only [one_smul] using ((((hasDerivAt_id' a.1).sub_const a.1).smul_const d).const_add a.2)
  have ha : x a.1 = a.2 := by simp [x]
  have h : HasDerivAt (fun u => (u,x u)) (1,d) a.1 := by
    simpa using ((hasDerivAt_id' a.1).hasFDerivAt.prodMk hx.hasFDerivAt).hasDerivAt
  have hD := ((smoothG hf y v).differentiableAt (by norm_num)).hasFDerivAt
  have e := hD.comp_hasDerivAt_of_eq a.1 h (by simp [ha])
  funext i
  have e' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i).hasFDerivAt.comp_hasDerivAt a.1 e
  have h' := law (f := f) (by rwa [ha]) hx y v i
  rw [ha] at h'
  exact e'.unique h'

theorem stateDerivative (hf : ContDiffAt ℝ 4 f a.2) (y v : X m) (d : X n) :
    fderiv ℝ (G f y v) a (0,d) = A f y v a *ᵥ d := by
  rw [show ((0:ℝ),d) = (1,d) - ((1:ℝ),(0:X n)) by simp,
    map_sub, fullDerivative hf y v d,fullDerivative hf y v 0, mulVec_zero]
  abel

theorem regular (hf : ContDiffAt ℝ 4 f a.2) (y v : X m)
    (hg : G f y v a = 0) (hp : (A f y v a).PosDef) :
    ∃ x : ℝ → X n, x a.1 = a.2 ∧ ContDiffAt ℝ 3 x a.1 ∧
      (∀ᶠ t in 𝓝 a.1, G f y v (t,x t) = 0) ∧
      (∀ᶠ p in 𝓝 a, G f y v p = 0 → x p.1 = p.2) ∧
      A f y v a *ᵥ deriv x a.1 = b f v a.2 ∧
      HasDerivAt (Path.finalLoss (f ∘ x) y v)
        (-((1-a.1)*(deriv x a.1 ⬝ᵥ A f y v a *ᵥ deriv x a.1))) a.1 := by
  have hc := smoothG hf y v
  let D := fderiv ℝ (G f y v) a
  let L := D.comp (ContinuousLinearMap.inr ℝ ℝ (X n))
  have hi : Function.Injective L := by
    intro u w he
    apply Matrix.mulVec_injective_of_isUnit hp.isUnit
    rw [← stateDerivative hf y v u,← stateDerivative hf y v w]
    exact he
  have hb : Function.Bijective L :=
    ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩
  obtain ⟨x,ha,hx,hs,hu,hd⟩ := Branch.graph _ D a hg
    (hc.differentiableAt (by norm_num)).hasFDerivAt hc hb
  change fderiv ℝ (G f y v) a (1,deriv x a.1) = 0 at hd
  rw [fullDerivative hf] at hd
  refine ⟨x,ha,hx,hs,hu,sub_eq_zero.mp hd,?_⟩
  obtain ⟨hz,hJ⟩ := chains (f := f) (by rwa [ha])
    (hx.differentiableAt (by norm_num)).hasDerivAt
  have h := Path.branch_rate (fun u => J f (x u)) (f ∘ x) y v (K f (x a.1)) a.1
    (deriv x a.1) hz hJ hs
  have er : Path.residual (f ∘ x) y v a.1 = (fun j => f a.2 j - (y j + a.1 * v j)) := by
    funext j
    simp only [Path.residual, Function.comp_apply, ha]
  simp only [er,ha] at h
  exact h
end OSG.Flow
