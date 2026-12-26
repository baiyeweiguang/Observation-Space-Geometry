import OSGFull.AntipodeFan
noncomputable section
namespace OSG.Antipode
abbrev Point (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def axis (i : Fin n) : Point n := fun j => if i=j then 1 else 0
def axes (n : ℕ) := (List.finRange n).map axis
def mag (x : Point n) : Point n := fun j => |x j|

theorem axes_len (n : ℕ) : (axes n).length = n := by simp [axes]

theorem mag_signed {l t : List (Point n)} (h : Signed t l) : t.map mag = l.map mag := by
  induction h with
  | nil => rfl
  | @cons x y l t h _ ih =>
    have he : mag x = mag y := by
      rcases h with rfl|rfl
      · rfl
      · funext j;simp [mag]
    simp only [List.map_cons,he,ih]

theorem mag_sub {l t : List (Point n)} (h : Signed t l) (hl : l.Sublist (axes n)) :
    (t.map mag).Sublist (axes n) := by
  have hh := hl.map mag
  have he : (axes n).map mag = axes n := by
    rw [axes,List.map_map]
    exact List.map_congr_left fun i _ => by funext j; simp [mag,axis,apply_ite abs]
  rw [mag_signed h]
  rwa [he] at hh

theorem axes_clean {l t : List (Point n)} (h : Signed t l) (hl : l.Sublist (axes n)) :
    ∀ x ∈ t, ∃ i, |x i| = 1 ∧ ∀ y ∈ t, y i ≠ -x i := by
  have ha : Function.Injective (axis (n := n)) := by
    intro i j he
    by_contra hij
    have e := congrFun he j
    simp [axis,hij] at e
  have hd := (List.nodup_finRange n).map ha
  have hs := mag_sub h hl
  have hi := List.inj_on_of_nodup_map (hd.sublist hs)
  have hx (x) (hm : x ∈ t) : ∃ i, axis i = mag x := by
    have hu := hs.subset (List.mem_map_of_mem hm)
    obtain ⟨i,_,he⟩ := List.mem_map.mp hu
    exact ⟨i,he⟩
  intro x hm
  obtain ⟨i,he⟩ := hx x hm
  have hv : |x i| = 1 := by
    change mag x i = _
    rw [← he,axis,if_pos rfl]
  refine ⟨i,hv,fun y hy hyi => ?_⟩
  obtain ⟨j,hj⟩ := hx y hy
  have hji : j=i := by
    by_contra e
    have hu := congrFun hj i
    simp [axis,e,mag,hyi,hv] at hu
  subst j
  have e := hi hm hy (he.symm.trans hj)
  rw [← e] at hyi
  have : x i=0 := by linarith
  simp [this] at hv

def fixed (l : List (Point n)) :=
  (∀ x ∈ l, ∀ i, |x i| ≤ 1) ∧ (l ≠ [] → ∃ i, ∃ b : ℝ, |b| = 1 ∧ ∀ x ∈ l, x i=b)

def corner (l : List (Point n)) : Point n := fun i =>
  (if ∃ x ∈ l, x i = 1 then 1 else 0) - (if ∃ x ∈ l, x i = -1 then 1 else 0)

theorem corner_neg (l : List (Point n)) :
    corner (l.map (fun x => -x)) = -corner l := by
  funext i
  have he (b : ℝ) : (∃ x ∈ l.map (fun x => -x), x i=b) ↔ ∃ x ∈ l, x i= -b := by
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact ⟨z,hz,by simp [← e]⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨-x,List.mem_map_of_mem (f := fun x => -x) hx,by simp [e]⟩
  unfold corner
  simp only [he,Pi.neg_apply,neg_neg,neg_sub]

theorem corner_bound (l : List (Point n)) (i : Fin n) : |corner l i| ≤ 1 := by
  unfold corner;split <;> split <;> norm_num

theorem Flag.common {A : Type} {c : List A → A} {l t : List A} (h : Flag c l t)
    (ht : t ≠ []) :
    ∃ x ∈ l, ∀ y ∈ t, ∃ s : List A, x ∈ s ∧ s ⊆ l ∧ y = c s := by
  induction h with
  | nil => contradiction
  | @step l s t hs he hf ih =>
    by_cases h₀ : t = []
    · subst t
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (by intro e;rw [e] at he;simp at he)
      exact ⟨x,hx,fun y hy => ⟨l,hx,List.Subset.refl _,by simpa using hy⟩⟩
    obtain ⟨x,hx,hv⟩ := ih h₀
    refine ⟨x,hs hx,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨l,hs hx,List.Subset.refl _,rfl⟩
    obtain ⟨r,hr,hr',e⟩ := hv y hy
    exact ⟨r,hr,hr'.trans hs,e⟩

theorem corner_fixed {l t m : List (Point n)} (h : Signed t l) (hl : l.Sublist (axes n))
    (hf : Flag corner t m) : fixed m := by
  by_cases hm : m=[]
  · subst m; simp [fixed]
  obtain ⟨x,hx,hs⟩ := hf.common hm
  obtain ⟨i,hi,hv⟩ := axes_clean h hl x hx
  refine ⟨fun y hy j => ?_,fun _ => ⟨i,x i,hi,fun y hy => ?_⟩⟩
  · obtain ⟨s,_,_,rfl⟩ := hs y hy
    exact corner_bound s j
  · obtain ⟨s,h₁,h₂,rfl⟩ := hs y hy
    unfold corner
    rcases le_total 0 (x i) with e|e
    · rw [abs_of_nonneg e] at hi
      have hh : ¬∃ z ∈ s, z i= -1 := by
        rintro ⟨z,hz,hzi⟩;exact hv z (h₂ hz) (by rw [hi,hzi])
      rw [if_pos ⟨x,h₁,hi⟩,if_neg hh,hi,sub_zero]
    · rw [abs_of_nonpos e] at hi
      have hxi : x i = -1 := by linarith
      have hh : ¬∃ z ∈ s, z i=1 := by
        rintro ⟨z,hz,hzi⟩;exact hv z (h₂ hz) (by rw [hzi,hi])
      rw [if_pos (show ∃ z ∈ s, z i= -1 from ⟨x,h₁,hxi⟩),if_neg hh,hxi,zero_sub]

end OSG.Antipode
