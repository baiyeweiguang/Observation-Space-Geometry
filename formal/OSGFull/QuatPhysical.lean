import OSGFull.QuatCompact
open Matrix ObsGeom OSG.Packing OSG.Oblique Set
noncomputable section
namespace OSG.Quat
def matchTag (s : Rig) (c : Atlas) (d : ℝ) :=
  c.2.2.1 = guard (obs s) d ∧ c.2.2.2 = guard (Oblique.flip (obs s)) d
variable {Y σ d : ℝ} {s : Rig} {p : Pair} {c : Atlas}

theorem gate_eq (hm : matchTag s c d) (dir : Bool) (p : Pair) :
    gate c dir = guard (scene (prior s dir) (points p dir)) d := by
  cases dir
  · exact hm.1
  · exact hm.2

theorem forward (hd : large Y σ d) (h : Valid (scene s p) Y σ) (hm : matchTag s c d)
    (dir k : Bool) (hk : admitted c (dir,k)) (z : ℝ × ℝ) :
    encoded p (dir,k) z ⬝ᵥ kernel c s =
      denominator (obs s) d * (if k then near else ordinary)
        (scene (prior s dir) (points p dir)) z := by
  let r := scene (prior s dir) (points p dir)
  have hv : Valid r Y σ := by cases dir; exact h;exact h.swap
  have he : denominator (obs s) d = denominator r d := by
    cases dir
    · rfl
    · exact (switched (scene s p) d).symm
  have wt (b : Bool) : weight c b s = factor (scene (prior s b) (points p b)) d := by
    rw [weight,gate_eq hm b p];rfl
  have w₁ : weight c dir s = factor r d := wt dir
  have w₂ : weight c (!dir) s = factor (Oblique.flip r) d := by
    rw [wt]
    cases dir
    · rfl
    · simp [r,prior,points,Rig.swap,scene,Oblique.flip,Prod.swap]
  rw [encode,he]
  cases k
  · change weight c dir s * weight c (!dir) s * num r false z = denominator r d * ordinary r z
    rw [main_numerator hv,w₁,w₂]
    simp only [num,Bool.false_eq_true,if_false];ring
  · have hg : gate c dir = true := hk.resolve_left (by simp)
    rw [gate_eq hm dir p] at hg
    change 1 * weight c (!dir) s * num r true z = denominator r d * near r z
    rw [near_numerator hv hd ((truth _ _).1.mp hg),w₂]
    simp only [num,if_true];ring
end OSG.Quat
