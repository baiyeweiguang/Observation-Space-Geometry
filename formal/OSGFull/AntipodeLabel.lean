import OSGFull.AntipodeBoundary
open Finset
noncomputable section
namespace OSG.Antipode
open scoped Classical

abbrev Color (d : ℕ) := Fin d × Bool
variable {d : ℕ}
def opp (a : Color d) : Color d := (a.1,!a.2)
def compatible (l : List (Color d)) :=
  ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b
def plus (l : List (Color d)) := ∃ a ∈ l, a.2=true ∧ ∀ b ∈ l, a.1 ≤ b.1

theorem plus_perm {l m : List (Color d)} (h : l.Perm m) : plus l ↔ plus m := by
  simp only [plus,h.mem_iff]

theorem plus_test {l : List (Color d)} (hc : compatible l) (a : Color d)
    (ha : a ∈ l) (hm : ∀ b ∈ l, a.1 ≤ b.1) : plus l ↔ a.2=true := by
  refine ⟨?_,fun he => ⟨a,ha,he,hm⟩⟩
  rintro ⟨b,hb,ht,hl⟩
  rw [hc a ha b hb (le_antisymm (hm b hb) (hl a ha)),ht]

theorem plus_opp {l : List (Color d)} (hc : compatible l) (hl : l ≠ []) :
    plus (l.map opp) ↔ ¬plus l := by
  have hn : l.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image l.toFinset Prod.fst hn
  have h₁ : a ∈ l := List.mem_toFinset.mp ha
  have h₂ : ∀ b ∈ l, a.1 ≤ b.1 := fun b hb => hm _ (List.mem_toFinset.mpr hb)
  have hh : compatible (l.map opp) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => congrArg opp (hc _ hu _ hv e)
  have h₃ : ∀ b ∈ l.map opp, (opp a).1 ≤ b.1 := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact h₂ v hv
  rw [plus_test hc a h₁ h₂,plus_test hh _ (List.mem_map_of_mem h₁) h₃]
  simp [opp]

def fan (d : ℕ) : ℕ → Co (Color d)
  | 0 => fun l => if l = [] then 1 else 0
  | k+1 => fun l => if plus l then δ (fan d k) l else 0

theorem fan_alt (d k : ℕ) : Sym (fan d k) ∧ Alt (fan d k) := by
  induction k with
  | zero =>
    constructor
    · intro l m h
      simp only [fan,← List.length_eq_zero_iff,h.length_eq]
    · intro l hl;exact if_neg (by rintro rfl;exact hl .nil)
  | succ k ih =>
    constructor
    · intro l m h
      simp only [fan,plus_perm h,Sym.boundary ih.1 h]
    · intro l h
      simp only [fan,ih.2.boundary ih.1 _ h,ite_self]

theorem fan_top {l : List (Color d)} (hc : compatible l) (hl : d < l.length) (k : ℕ) :
    fan d k l = 0 := by
  apply (fan_alt d k).2
  intro hn
  have hv := (List.Nodup.map_on (f := Prod.fst) hc hn).length_le_card
  rw [List.length_map,Fintype.card_fin] at hv
  omega

theorem fan_rule (k : ℕ) (l : List (Color d)) (hc : compatible l) :
    fan d (k+1) l + fan d (k+1) (l.map opp) = δ (fan d k) l := by
  induction k generalizing l with
  | zero =>
    by_cases hl : l = []
    · subst l;simp [fan,δ]
    have he : pull opp (fan d 0) = fan d 0 := by funext t; simp [pull,fan]
    have hh : δ (fan d 0) (l.map opp) = δ (fan d 0) l := by
      change pull opp (δ (fan d 0)) l = _
      rw [← δ_pull,he]
    change (if plus l then δ (fan d 0) l else 0) +
      (if plus (l.map opp) then δ (fan d 0) (l.map opp) else 0) = _
    rw [hh]
    by_cases hp : plus l <;> simp [plus_opp hc hl,hp]
  | succ k ih =>
    by_cases hl : l = []
    · subst l;simp [fan,δ]
    have e : δ (fan d (k+1) + pull opp (fan d (k+1))) l = δ (δ (fan d k)) l := by
      exact δ_local _ _ _ fun t ht _ =>
        ih t (fun a ha b hb => hc a (ht ha) b (ht hb))
    rw [δ_add,δ_pull,Pi.add_apply,δ_square] at e
    have hh : δ (fan d (k+1)) (l.map opp) = δ (fan d (k+1)) l :=
      Eq.symm (add_right_cancel (e.trans (twice _).symm))
    change (if plus l then δ (fan d (k+1)) l else 0) +
      (if plus (l.map opp) then δ (fan d (k+1)) (l.map opp) else 0) = _
    rw [hh]
    by_cases hp : plus l <;> simp [plus_opp hc hl,hp]

end OSG.Antipode
