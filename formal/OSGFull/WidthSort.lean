import OSGFull.HingeProfile
import ObsGeom.BoundaryWidth
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.LocallyFinite
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n : ℕ}

abbrev Knots (n : ℕ) := Fin n → ℝ

def sorted (x : Knots n) := x ∘ Tuple.sort x

theorem sort_cont : Continuous (sorted (n := n)) := by
  let S := fun e : Equiv.Perm (Fin n) => {x : Knots n | Monotone (x ∘ e)}
  refine (locallyFinite_of_finite S).continuous ?_ ?_ ?_
  · exact Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_iUnion.mpr ⟨Tuple.sort x,Tuple.monotone_sort x⟩
  · intro e
    have he : S e = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x : Knots n | x (e i) ≤ x (e j)} := by
      ext x
      simp only [Set.mem_iInter,S,Set.mem_setOf_eq]
      exact ⟨fun h i j hij => h hij,fun h i j hij => h i j hij⟩
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  · intro e
    have h : Continuous (fun x : Knots n => x ∘ e) :=
      continuous_pi fun i => continuous_apply _
    exact h.continuousOn.congr fun x hx => Tuple.unique_monotone (Tuple.monotone_sort x) hx

theorem sort_profile (x : Knots n) (s : ℝ) :
    Hinge.profile (sorted x) s = Hinge.profile x s :=
  Fintype.sum_equiv (Tuple.sort x) _ _ fun _ => rfl

def unit (n : ℕ) : ℝ := 1/n
def start (x : Knots n) (i : Fin n) := x i + (i.val:ℝ)*unit n
def stop (x : Knots n) (i : Fin n) := start x i + unit n
def step (a t : ℝ) := max (t-a) 0
def pause (x : Knots n) (i : Fin n) (t : ℝ) := step (start x i) t - step (stop x i) t
def pos (x : Knots n) (t : ℝ) := t - ∑ i, pause x i t

theorem unit_pos (hn : 0 < n) : 0 < unit n := by unfold unit; positivity

theorem ordered {x : Knots n} (h : Monotone x) {i j : Fin n} (hij : i < j) :
    stop x i ≤ start x j := by
  have hj : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
  have hu := (unit_pos (show 0 < n from Nat.zero_lt_of_lt i.isLt)).le
  unfold stop start
  linarith [h hij.le,mul_le_mul_of_nonneg_right hj hu]

theorem pause_cont (i : Fin n) (t : ℝ) : Continuous (fun x : Knots n => pause x i t) := by
  unfold pause step stop start
  fun_prop

theorem pos_cont (t : ℝ) : Continuous (fun x : Knots n => pos x t) := by
  unfold pos pause step stop start
  fun_prop

theorem step_bounds {s t : ℝ} (h : s ≤ t) (a : ℝ) :
    0 ≤ step a t - step a s ∧ step a t - step a s ≤ t-s := by
  unfold step
  grind

theorem step_antitone {s t : ℝ} (h : s ≤ t) {a b : ℝ} (hab : a ≤ b) :
    step b t - step b s ≤ step a t - step a s := by
  unfold step
  grind

theorem pause_mono (x : Knots n) (i : Fin n) : Monotone (pause x i) := by
  intro s t h
  have hs : start x i ≤ stop x i :=
    le_add_of_nonneg_right (unit_pos (Nat.zero_lt_of_lt i.isLt)).le
  unfold pause
  linarith [step_antitone h hs]

end OSG.Width
