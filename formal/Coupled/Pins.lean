import Coupled.Pixel

/-! Completion of squares, including the offset and the offset point. -/
noncomputable section
namespace Coupled

def arm (p q r s : ℝ) := -(p*r+q*s)

theorem normal_bound (p q r s : ℝ) :
    sq3 r s (arm p q r s) ≤ (1+p^2+q^2)*sq2 r s := by
  unfold arm sq3 sq2
  linarith only [sq_nonneg (p*s-q*r)]

theorem norm_bound {M : ℝ} (hM : 0 ≤ M) (p q r s : ℝ) :
    sq3 r s (arm p q r s) ≤ size M p q r s * sq2 r s := by
  have h : 0 ≤ sq2 r s := by unfold sq2; positivity
  unfold size
  linarith only [normal_bound p q r s, sq_nonneg (sq2 r s),mul_nonneg hM h]

theorem size_positive {M : ℝ} (hM : 0 ≤ M) (p q r s : ℝ) :
    0 < size M p q r s := by
  unfold size sq2
  positivity

theorem offset_bound {M : ℝ} (hM : 0 ≤ M) (p q r s : ℝ) :
    7/8*sq2 r s ≤ sq2 r s - sq3 r s (arm p q r s)/(8*size M p q r s) := by
  have hS := size_positive hM p q r s
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (by positivity : 0 < 8*size M p q r s)]
  linarith only [norm_bound hM p q r s]

theorem pin_depth {M : ℝ} (hM : 0 ≤ M) (p q r s : ℝ) :
    7/8 ≤ 1-arm p q r s/(8*size M p q r s) := by
  have hS := size_positive hM p q r s
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (by positivity : 0 < 8*size M p q r s)]
  unfold arm size sq2
  linarith [sq_nonneg (p+r),sq_nonneg (q+s),sq_nonneg p,sq_nonneg q,
    sq_nonneg r,sq_nonneg s]

theorem pin_coordinate {d K : ℝ} (hd : 0 < d) (hk : 0 < K) (x p a : ℝ) :
    K*(x/d-p)^2+2*a*(x/d-p) =
      K/d^2*(x-d*(p-a/K))^2-a^2/K := by
  field_simp
  ring

theorem pin_identity {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (p q r s x y z : ℝ) :
    let K := 8*size M p q r s
    let l := arm p q r s
    quad M p q r s (x/d-p) (y/d-q) (z/d-1) =
      sq2 r s - sq3 r s l / K + K/d^2 *
         sq3 (x-d*(p-r/K)) (y-d*(q-s/K)) (z-d*(1-l/K)) := by
  intro K l
  have hs := size_positive hM p q r s
  have hk : 0 < K := by unfold K; positivity
  have hx := pin_coordinate hd hk x p r
  have hy := pin_coordinate hd hk y q s
  have hz := pin_coordinate hd hk z 1 l
  have h : quad M p q r s (x/d-p) (y/d-q) (z/d-1) =
      sq2 r s+(K*(x/d-p)^2+2*r*(x/d-p))+(K*(y/d-q)^2+2*s*(y/d-q))+
      (K*(z/d-1)^2+2*l*(z/d-1)) := by
    unfold quad sq3 K l arm
    ring
  rw [h,hx,hy,hz]
  unfold sq3
  ring

inductive Label
  | cap
  | pin (p q d : ℝ) (hd : 0 < d)

def cost (M u v : ℝ) (c : Label) (x y z : ℝ) :=
  match c with
  | .cap => M
  | .pin p q d _ => support M u v p q d x y z

theorem atom_minimum {M : ℝ} (hM : 0 ≤ M) (u v x y z : ℝ) :
    (∀ c, loss M u v x y z ≤ cost M u v c x y z) ∧
    (∃ c, loss M u v x y z = cost M u v c x y z) := by
  constructor
  · intro c
    cases c with
    | cap => exact loss_ceiling _ _ _ _ _ _
    | pin p q d hd => exact support_upper hM hd u v p q x y z
  rcases pixel_attained M u v x y z with h|⟨p,q,d,hd,h⟩
  · exact ⟨.cap,h⟩
  · exact ⟨.pin p q d hd,h⟩

end Coupled
