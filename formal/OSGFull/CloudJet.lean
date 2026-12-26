import OSGFull.CloudIdentity
import OSGFull.Variation
open Matrix ObsGeom Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
def acc (f : ℝ → X) := deriv (deriv f) 0
abbrev smooth (f : ℝ → X) := ContDiffAt ℝ 2 f 0

theorem twice {f : ℝ → X} (h : smooth f) : DifferentiableAt ℝ (deriv f) 0 := by
  have hh := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hh.clm_apply (differentiableAt_const (1:ℝ))

theorem acc_sum {f g : ℝ → X} (h : smooth f) (k : smooth g) :
    acc (fun t => f t + g t) = acc f + acc g := by
  have he : deriv (fun t => f t + g t) =ᶠ[𝓝 0] fun t => deriv f t + deriv g t := by
    filter_upwards [h.eventually (by norm_num),k.eventually (by norm_num)] with t a b
    exact ((a.differentiableAt (by norm_num)).hasDerivAt.fun_add
      (b.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact he.deriv_eq.trans ((twice h).hasDerivAt.fun_add (twice k).hasDerivAt).deriv

theorem acc_diff {f g : ℝ → X} (h : smooth f) (k : smooth g) :
    acc (fun t => f t - g t) = acc f - acc g := by
  have he : deriv (fun t => f t - g t) =ᶠ[𝓝 0] fun t => deriv f t - deriv g t := by
    filter_upwards [h.eventually (by norm_num),k.eventually (by norm_num)] with t a b
    exact ((a.differentiableAt (by norm_num)).hasDerivAt.sub
      (b.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact he.deriv_eq.trans ((twice h).hasDerivAt.sub (twice k).hasDerivAt).deriv

theorem acc_linear (B : X →L[ℝ] Y) {f : ℝ → X} (h : smooth f) :
    acc (fun t => B (f t)) = B (acc f) := by
  have he : deriv (fun t => B (f t)) =ᶠ[𝓝 0] fun t => B (deriv f t) := by
    filter_upwards [h.eventually (by norm_num)] with t a
    exact (B.hasFDerivAt.comp_hasDerivAt t (a.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact he.deriv_eq.trans (B.hasFDerivAt.comp_hasDerivAt 0 (twice h).hasDerivAt).deriv

theorem acc_product (B : X →L[ℝ] Y →L[ℝ] Z) {f : ℝ → X} {g : ℝ → Y}
    (h : smooth f) (k : smooth g) (h0 : f 0 = 0) (k0 : g 0 = 0) :
    acc (fun t => B (f t) (g t)) = (2:ℝ) • B (deriv f 0) (deriv g 0) := by
  have he : deriv (fun t => B (f t) (g t)) =ᶠ[𝓝 0]
      fun t => B (deriv f t) (g t) + B (f t) (deriv g t) := by
    filter_upwards [h.eventually (by norm_num),k.eventually (by norm_num)] with t a b
    exact ((B.hasFDerivAt.comp_hasDerivAt t (a.differentiableAt (by norm_num)).hasDerivAt).clm_apply
      (b.differentiableAt (by norm_num)).hasDerivAt).deriv
  have ha := (B.hasFDerivAt.comp_hasDerivAt 0 (twice h).hasDerivAt).clm_apply
    (k.differentiableAt (by norm_num)).hasDerivAt
  have hb := (B.hasFDerivAt.comp_hasDerivAt 0 (h.differentiableAt (by norm_num)).hasDerivAt).clm_apply
    (twice k).hasDerivAt
  exact he.deriv_eq.trans (by simpa [h0,k0,two_smul] using (ha.fun_add hb).deriv)

def crossL : V3 →L[ℝ] V3 →L[ℝ] V3 :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (crossProduct (R := ℝ))).toContinuousLinearMap

def dot (v : V3) : V3 →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ v).toContinuousLinearMap
end OSG.Cloud
