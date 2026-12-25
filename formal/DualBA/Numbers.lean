import DualBA.Core
namespace DualBA
noncomputable section

def H : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => 4*H (n+1) + H n

theorem H_increasing (n : ℕ) : H n < H (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change H (n+1) < 4*H (n+1)+H n
    omega

theorem H_threshold : H 5 = 682 ∧ H 7 = 12238 ∧
    (1001^2-1000^2)*H 5 < 2*1001*1000 ∧
    2*1001*1000 ≤ (1001^2-1000^2)*H 7 := by decide

theorem main_width {L U : ℝ}
    (hl : L = 2723710602567059354414922 / (2:ℝ)^98)
    (hu : U = 2723710602567061917285769 / (2:ℝ)^98) :
    0 < U-L ∧ U-L < 809 / (10:ℝ)^23 := by
  rw [hl,hu]
  norm_num

theorem main_conditional {D opt U : ℝ}
    (h0 : 2723710602567059354414922 / (2:ℝ)^98 ≤ D)
    (h1 : D ≤ opt) (h2 : opt ≤ U)
    (h3 : U ≤ 2723710602567061917285769 / (2:ℝ)^98) :
    U-opt < 809 / (10:ℝ)^23 ∧ opt-D < 809 / (10:ℝ)^23 := by
  have h := (main_width rfl rfl).2
  constructor <;> linarith

end
end DualBA
