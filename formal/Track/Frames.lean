import Track.Depth

/-! Euclidean identities for the independent-axis case, without a
matrix library or a numerical inverse. -/
namespace Track

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (a b : Vec) : ℝ := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩
def vscale (t : ℝ) (a : Vec) : Vec := ⟨t*a.x,t*a.y,t*a.z⟩
def vsub (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def vadd (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def triple (a b c : Vec) : ℝ := dot a (cross b c)
def cofSum (a b c : Vec) (p q r : ℝ) : Vec :=
  vadd (vadd (vscale p (cross b c)) (vscale q (cross c a)))
    (vscale r (cross a b))

theorem three_rows (a b c : Vec) (p q r : ℝ) :
    dot a (cofSum a b c p q r) = triple a b c*p ∧
    dot b (cofSum a b c p q r) = triple a b c*q ∧
    dot c (cofSum a b c p q r) = triple a b c*r := by
  refine ⟨?_,?_,?_⟩ <;> unfold cofSum triple dot vadd vscale cross <;> dsimp <;> ring

theorem reconstruct (a b c X : Vec) :
    cofSum a b c (dot a X) (dot b X) (dot c X) = vscale (triple a b c) X := by
  unfold cofSum triple dot vadd vscale cross
  simp only [Vec.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem compatible (a b c n X : Vec) (s : ℝ) (h : triple a b c ≠ 0) :
    dot n (cofSum a b c (dot a X) (dot b X) (dot c X)) = triple a b c*s ↔
    dot n X = s := by
  rw [reconstruct]
  have he : dot n (vscale (triple a b c) X) = triple a b c * dot n X := by
    unfold dot vscale
    dsimp
    ring
  rw [he, mul_right_inj' h]

theorem pivot_contraction (a b c p : Vec) (u v w : ℝ) :
    dot p (cofSum a b c u v w) =
      u * dot p (cross b c) + v * dot c (cross a p) + w * dot b (cross p a) := by
  unfold dot cofSum vadd vscale cross
  dsimp
  ring

theorem offset_square (d p : Vec) (t₀ : ℝ) :
    dot (vsub d (vscale t₀ p)) (vsub d (vscale t₀ p)) =
      dot d d - 2*t₀*dot p d + t₀^2*dot p p := by
  unfold dot vsub vscale
  dsimp
  ring

theorem unit_projection (a b : Vec) (ha : dot a a = 1) (hb : dot b b = 1) :
    dot (vsub a b) (vsub a b) = 2*(1-dot a b) ∧
    dot (cross a b) (cross a b) = 1 - (dot a b)^2 := by
  have he : dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
    unfold dot cross
    dsimp
    ring
  rw [he, ha, hb]
  constructor
  · unfold dot vsub at *
    dsimp at *
    linarith
  · ring

end Track
