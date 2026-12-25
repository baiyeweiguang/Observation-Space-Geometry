import CutRank.Rank
namespace CutRank
noncomputable section
variable {X Y Z W P Q : Type*}

theorem product_split {f g : X → Y → ℝ} (s : Split f Z) (t : Split g W) :
    Nonempty (Split (fun x y => f x y+g x y) (Z × W)) := by
  refine ⟨⟨fun i x => s.left i.1 x + t.left i.2 x,fun i y =>
    s.right i.1 y + t.right i.2 y,?_,?_⟩⟩
  · intro i x y
    linarith [s.upper i.1 x y,t.upper i.2 x y]
  · intro x y
    obtain ⟨i,hi⟩ := s.hit x y
    obtain ⟨j,hj⟩ := t.hit x y
    exact ⟨(i,j),by dsimp; linarith⟩

theorem union_split {f g : X → Y → ℝ} (s : Split f Z) (t : Split g W) :
    Nonempty (Split (fun x y => min (f x y) (g x y)) (Z ⊕ W)) := by
  refine ⟨⟨Sum.elim s.left t.left,Sum.elim s.right t.right,?_,?_⟩⟩
  · rintro (z|w) x y
    · exact (min_le_left _ _).trans (s.upper z x y)
    · exact (min_le_right _ _).trans (t.upper w x y)
  · intro x y
    rcases le_total (f x y) (g x y) with h | h
    · obtain ⟨z,hz⟩ := s.hit x y
      exact ⟨Sum.inl z,(min_eq_left h).trans hz⟩
    · obtain ⟨w,hw⟩ := t.hit x y
      exact ⟨Sum.inr w,(min_eq_right h).trans hw⟩

/-- A local min-plus operator on the left. Includes projection and changing a grid. -/
theorem transform_left {f : X → Y → ℝ} (s : Split f Z) (K : P → X → ℝ)
    (g : P → Y → ℝ) (u : Z → P → ℝ)
    (low : ∀ p y x,g p y ≤ f x y+K p x) (get : ∀ p y,∃ x,g p y=f x y+K p x)
    (lo : ∀ z p x,u z p ≤ s.left z x+K p x)
    (sel : ∀ z p,∃ x,u z p=s.left z x+K p x) : Nonempty (Split g Z) := by
  refine ⟨⟨u,s.right,?_,?_⟩⟩
  · intro z p y
    obtain ⟨x,h⟩ := sel z p
    linarith [low p y x,s.upper z x y]
  · intro p y
    obtain ⟨x,hx⟩ := get p y
    obtain ⟨z,hz⟩ := s.hit x y
    obtain ⟨v,hv⟩ := sel z p
    exact ⟨z,by linarith [lo z p x,low p y v,s.upper z v y]⟩

theorem flip {f : X → Y → ℝ} (s : Split f Z) :
    Nonempty (Split (fun y x => f x y) Z) := by
  refine ⟨⟨s.right,s.left,?_,?_⟩⟩
  · intro z y x; linarith [s.upper z x y]
  · intro y x
    obtain ⟨z,hz⟩ := s.hit x y
    exact ⟨z,by linarith⟩

theorem no_increase [Nonempty X] {f g : X → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) {e : ℝ}
    (h : ∀ x, |f x-g x| ≤ e) : |iInf f-iInf g|≤e := by
  have a : iInf f-e ≤ iInf g := by
    apply le_ciInf
    intro x
    linarith [(abs_le.mp (h x)).2,ciInf_le hf x]
  have b : iInf g-e ≤ iInf f := by
    apply le_ciInf
    intro x
    linarith [(abs_le.mp (h x)).1,ciInf_le hg x]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem merge_error {a b c d r s : ℝ} (ha : |a-b|≤r) (hc : |c-d|≤s) :
    |(a+c)-(b+d)|≤r+s := by
  rw [show a+c-(b+d)=a-b+(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hc)

theorem independent_minima {f : X → Y → ℝ} (a : X → ℝ) (b : Y → ℝ)
    (x : X) (y : Y) (ha : ∀ i,a x≤a i) (hb : ∀ j,b y≤b j)
    (h : ∀ i j,f i j=a i+b j) : ∀ i j,f x y≤f i j := by
  intro i j
  rw [h,h]
  exact add_le_add (ha i) (hb j)

end
end CutRank
