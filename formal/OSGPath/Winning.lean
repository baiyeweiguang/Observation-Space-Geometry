import OSGPath.Envelope
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace OSG.Winning
open Set
variable {X : Type}

def wins (F H : X → ℝ) (x : X) := ∀ y, F x + H x ≤ F y + H y
def graph (C : Set (X → ℝ)) (F : X → ℝ) :=
 {p : X × ℝ | (∃ H ∈ C, wins F H p.1) ∧ F p.1 = p.2}
def radial (C : Set (X → ℝ)) :=
 ∀ H ∈ C, ∀ t ∈ Icc (0:ℝ) 1, (fun x => t * H x) ∈ C

theorem bound {C : Set (X → ℝ)} {F G H : X → ℝ} (hr : radial C)
    (he : ∀ L ∈ C, ∃ x, wins F L x) (hs : ∀ L ∈ C, ∀ x, wins F L x ↔ wins G L x)
    (hh : H ∈ C) (a b : X) (ha : ∀ x, F a ≤ F x) (hb : wins F H b) :
    F b - G b ≤ F a - G a := by
  by_contra! hn
  let d := (F b - G b) - (F a - G a)
  have hd : 0 < d := sub_pos.mpr hn
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((H a - H b)/d) 0)
  have h₀ : (0:ℝ) < N := (le_max_right _ _).trans_lt hN
  have h₁ : H a - H b < N*d :=
    (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt hN)
  have hn0 : N ≠ 0 := by exact_mod_cast h₀.ne'
  let L := fun (i : ℕ) (x : X) => (i:ℝ)/N * H x
  have hc (i : ℕ) (hi : i ≤ N) : L i ∈ C :=
    hr H hh _ ⟨div_nonneg (Nat.cast_nonneg _) h₀.le,(div_le_one h₀).mpr (by exact_mod_cast hi)⟩
  have sel (i : ℕ) : ∃ x, i ≤ N → wins F (L i) x := by
    by_cases h : i ≤ N
    · obtain ⟨x,hx⟩ := he _ (hc i h)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨a,fun e => (h e).elim⟩
  choose u hu using sel
  let x (i : ℕ) := if i = 0 then a else if i = N then b else u i
  have hxa : x 0 = a := by simp [x]
  have hxb : x N = b := by simp [x,hn0]
  have win (i : ℕ) (hi : i ≤ N) : wins F (L i) (x i) := by
    by_cases h : i = 0
    · subst i;rw [hxa];intro y;simpa [L] using ha y
    by_cases e : i = N
    · subst i;rw [hxb];intro y;simpa [L,h₀.ne'] using hb y
    simpa [x,h,e] using hu i hi
  let W (i : ℕ) := (N:ℝ) * (F (x i) - G (x i)) + H (x i)
  have step (i : ℕ) (hi : i < N) : W (i+1) ≤ W i := by
    have f := win (i+1) hi (x i)
    have g := (hs _ (hc i hi.le) _).mp (win i hi.le) (x (i+1))
    simp only [L,Nat.cast_add,Nat.cast_one] at f g
    field_simp at f g
    unfold W
    linarith
  have hsum : ∑ i ∈ Finset.range N, (W (i+1)-W i) ≤ 0 :=
    Finset.sum_nonpos fun i hi => sub_nonpos.mpr (step _ (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub] at hsum
  simp only [W,hxa,hxb] at hsum
  unfold d at h₁
  linarith

theorem recover {C : Set (X → ℝ)} {F G : X → ℝ}
    (he : ∀ L ∈ C, ∃ x, wins G L x)
    (hs : graph C F = graph C G) (L : X → ℝ) (hL : L ∈ C)
    (x : X) (hx : wins F L x) : wins G L x := by
  obtain ⟨y,hy⟩ := he L hL
  have h1 : (x,F x) ∈ graph C G := by rw [← hs];exact ⟨⟨L,hL,hx⟩,rfl⟩
  have h2 : (y,G y) ∈ graph C F := by rw [hs];exact ⟨⟨L,hL,hy⟩,rfl⟩
  have hfx : G x = F x := h1.2
  have hfy : F y = G y := h2.2
  intro z
  have hxy := hx y
  rw [hfy] at hxy
  rw [hfx]
  exact hxy.trans (hy z)

/-- Subtract the minimum of each profile before applying this theorem.
Tests need only have finite values at chosen winners. -/
theorem equivalence (C : Set (X → ℝ)) (F G : X → ℝ) (hr : radial C)
    (hf : ∀ L ∈ C, ∃ x, wins F L x) (hg : ∀ L ∈ C, ∃ x, wins G L x)
    (hf0 : ∃ x, F x = 0 ∧ ∀ y, 0 ≤ F y) (hg0 : ∃ x, G x = 0 ∧ ∀ y, 0 ≤ G y) :
    (∀ L ∈ C, ∀ x, wins F L x ↔ wins G L x) ↔ graph C F = graph C G := by
  refine ⟨fun hs => ?_, fun h L hL x => ⟨recover hg h L hL x,recover hf h.symm L hL x⟩⟩
  obtain ⟨a,ha,hn⟩ := hf0
  obtain ⟨b,hb,hm⟩ := hg0
  have eq (x : X) (H : X → ℝ) (hh : H ∈ C) (hx : wins F H x) : F x = G x := by
    have h := bound hr hf hs hh a x (fun y => ha.le.trans (hn y)) hx
    have k := bound hr hg (fun L hL u => (hs L hL u).symm) hh b x
      (fun y => hb.le.trans (hm y)) ((hs H hh x).mp hx)
    linarith [hn b,hm a]
  ext ⟨x,r⟩
  constructor
  · rintro ⟨⟨H,hh,hx⟩,hv⟩
    exact ⟨⟨H,hh,(hs _ hh _).mp hx⟩,(eq x H hh hx).symm.trans hv⟩
  · rintro ⟨⟨H,hh,hx⟩,hv⟩
    have he := (hs _ hh _).mpr hx
    exact ⟨⟨H,hh,he⟩,(eq x H hh he).trans hv⟩
end OSG.Winning
