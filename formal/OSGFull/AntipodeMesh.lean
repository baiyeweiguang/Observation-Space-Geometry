import OSGFull.AntipodeAxes
open Finset
noncomputable section
namespace OSG.Antipode
open scoped Classical
variable {n : ℕ} {l t : List (Point n)} {r : ℝ}

theorem max_spec (l : List (Point n)) (hl : l ≠ []) (i : Fin n) :
    ∃ x ∈ l, ∀ y ∈ l, y i ≤ x i := by
  have hn : l.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image l.toFinset (fun x => x i) hn
  exact ⟨x,List.mem_toFinset.mp hx,fun y hy => hm _ (List.mem_toFinset.mpr hy)⟩

def peak (l : List (Point n)) (i : Fin n) :=
  if h : l ≠ [] then (max_spec l h i).choose i else 0

def mid (l : List (Point n)) : Point n :=
  fun i => (peak l i - peak (l.map (fun x => -x)) i)/2

theorem mid_neg (l : List (Point n)) :
    mid (l.map (fun x => -x)) = -mid l := by
  funext i
  simp [mid,List.map_map]
  ring

theorem extremes (hl : l ≠ []) (i : Fin n) :
    ∃ x ∈ l, ∃ y ∈ l, mid l i = (x i + y i)/2 ∧
      ∀ z ∈ l, x i ≤ z i ∧ z i ≤ y i := by
  let u := l.map (fun x => -x)
  have hu : u ≠ [] := by simp [u,hl]
  let a := (max_spec u hu i).choose
  let b := (max_spec l hl i).choose
  obtain ⟨ha,ht⟩ := (max_spec u hu i).choose_spec
  obtain ⟨hb,hv⟩ := (max_spec l hl i).choose_spec
  obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
  refine ⟨x,hx,b,hb,?_,fun z hz => ⟨?_,hv z hz⟩⟩
  · unfold mid peak
    rw [dif_pos hl,dif_pos hu,← he]
    simp only [Pi.neg_apply,b]
    ring
  · have hm := ht (-z) (List.mem_map_of_mem (f := fun x => -x) hz)
    rw [← he,Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff] at hm
    exact hm

theorem in_interval (h : Flag mid l t) (i : Fin n) {a b : ℝ}
    (hc : ∀ x ∈ l, a ≤ x i ∧ x i ≤ b) (y) (hy : y ∈ t) :
    a ≤ y i ∧ y i ≤ b := by
  obtain ⟨_,_,h₁⟩ := h.common (List.ne_nil_of_mem hy)
  obtain ⟨s,hs,he,rfl⟩ := h₁ y hy
  obtain ⟨x,hx,z,hz,hm,_⟩ := extremes (List.ne_nil_of_mem hs) i
  rw [hm]
  obtain ⟨p,q⟩ := hc _ (he hx)
  obtain ⟨u,v⟩ := hc _ (he hz)
  constructor <;> linarith

theorem mid_fixed (h : Flag mid l t) (hf : fixed l) : fixed t := by
  constructor
  · intro x hx i
    exact abs_le.mpr (in_interval h i (fun y hy => abs_le.mp (hf.1 y hy i)) x hx)
  · intro ht
    obtain ⟨x,hx,_⟩ := h.common ht
    obtain ⟨i,b,hb,hc⟩ := hf.2 (List.ne_nil_of_mem hx)
    refine ⟨i,b,hb,fun y hy => ?_⟩
    have he := in_interval h i (a := b) (b := b) (fun z hz => by rw [hc z hz];simp) y hy
    exact le_antisymm he.2 he.1

def mesh (l : List (Point n)) (r : ℝ) :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ i, |x i-y i| ≤ r

theorem coarse (h : fixed l) : mesh l 2 := by
  intro x hx y hy i
  obtain ⟨a,b⟩ := abs_le.mp (h.1 _ hx i)
  obtain ⟨c,d⟩ := abs_le.mp (h.1 _ hy i)
  rw [abs_le];constructor <;> linarith

theorem mid_radius (h : mesh l r) (i : Fin n) (x) (hx : x ∈ l) :
    mid l i - r/2 ≤ x i ∧ x i ≤ mid l i + r/2 := by
  obtain ⟨a,ha,b,hb,he,hx'⟩ := extremes (List.ne_nil_of_mem hx) i
  have hw := (abs_le.mp (h b hb a ha i)).2
  obtain ⟨h₁,h₂⟩ := hx' x hx
  rw [he];constructor <;> linarith

theorem halves (h : Flag mid l t) (hm : mesh l r) (hr : 0 ≤ r) : mesh t (r/2) := by
  induction h with
  | nil => simp [mesh]
  | @step l s t hs _ h ih =>
    have h₁ (i : Fin n) := in_interval h i (fun x hx => mid_radius hm i x (hs hx))
    have h₂ := ih (fun x hx y hy => hm x (hs hx) y (hs hy))
    intro x hx y hy i
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · simp;positivity
    · obtain ⟨a,b⟩ := h₁ i y hy
      rw [abs_le];constructor <;> linarith
    · obtain ⟨a,b⟩ := h₁ i x hx
      rw [abs_le];constructor <;> linarith
    · exact h₂ x hx y hy i
end OSG.Antipode
