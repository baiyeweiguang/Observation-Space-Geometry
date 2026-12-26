import OSGFull.CostManyPivot
open Matrix ObsGeom OSG.Many Finset Module
noncomputable section
namespace OSG.CostMany
variable {I : Type} [DecidableEq I]
open scoped Classical

def chosen (l : List I) (a : Data I) := (scan (axes a).row l).1

theorem next (l : List I) (i : I) (a : Data I) :
    chosen (i::l) a =
    if trial (chosen l a) i a = 0 then chosen l a else insert i (chosen l a) := by
  have he := trial_iff (chosen l a) i a (scan_spec (axes a).row l).2.1
  simp only [chosen] at he ⊢
  rw [scan,if_congr he rfl rfl]
  cases scan (axes a).row l with
  | mk s n => dsimp only; split <;> rfl

theorem scan_run (l : List I) (F : Finset I → Data I → Out I) (n : ℕ)
    (h : ∀ s : Finset I, s.card ≤ 3 → Run (inputs I) (F s) n) :
    Run (inputs I) (fun a => F (chosen l a) a) (721*l.length+n) := by
  induction l generalizing F n with
  | nil => simpa only [List.length_nil,mul_zero,zero_add] using h ∅ (by simp)
  | cons i l ih =>
    let K := fun (s : Finset I) (a : Data I) =>
      if s.card ≤ 3 then F s a else (∅,none)
    have hk (s : Finset I) : Run (inputs I) (K s) n := by
      unfold K
      by_cases e : s.card ≤ 3
      · simp only [e,if_true]; exact h s e
      · simp only [if_neg e]; exact (Run.reject _).pad (Nat.zero_le _)
    let H := fun s a =>
      if trial s i a = 0 then F s a else K (insert i s) a
    have hb (s : Finset I) (hs : s.card ≤ 3) : Run (inputs I) (H s) (721+n) :=
      Run.branch (trial_expr s i hs) (h s hs) (hk (insert i s))
    have he (a : Data I) : F (chosen (i::l) a) a = H (chosen l a) a := by
      have hw : (chosen (i::l) a).card ≤ 3 := scan_width _ _
      rw [next] at hw ⊢
      unfold H K
      split
      · rfl
      · rename_i e
        rw [if_neg e] at hw
        exact (if_pos hw).symm
    simp only [he,List.length_cons]
    convert ih H (721+n) hb using 1
    omega

end OSG.CostMany
