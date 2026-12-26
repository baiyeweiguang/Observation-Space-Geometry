import OSGFull.HingeMargin
noncomputable section
open ObsGeom Matrix Set Filter Finset
open scoped Topology
namespace OSG.Hinge
variable {n : ℕ}

def scene (a : Fin n → ℝ) (b : B) (q : Fin n → Track) (t : ℝ) : Prop :=
  (∀ j, legal b (q j)) ∧ ∑ j, cost (a j) (q j) = t

def profile (a : Fin n → ℝ) (s : ℝ) := ∑ j, value s (a j)

theorem budget (n : ℕ) {x : ℝ} (hx : 0 < x) : ∃ e : ℝ, 0 < e ∧ (n : ℝ)*e < x := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have he := div_pos hx hp
  exact ⟨_,he,by linarith [mul_div_cancel₀ x hp.ne']⟩

theorem approached {s t : ℝ} {a : Fin n → ℝ} (hs : ∀ j, s-a j ≤ 1)
    (ht : profile a s < t) : atPose s ∈ boSub (scene a) t := by
  obtain ⟨e,he,he'⟩ := budget n (sub_pos.mpr ht)
  have near (j) : ∃ q, legal (atPose s) q ∧ cost (a j) q < value s (a j)+e := by
    obtain ⟨l,x,hl,hx⟩ := (bh_value (hs j) (value s (a j)+e)).mpr
      (lt_add_of_pos_right _ he)
    obtain ⟨q,hq,eq⟩ := realize s (a j) l x hl
    exact ⟨q,hq,eq ▸ hx⟩
  choose q hq hc using near
  refine ⟨q,_,⟨hq,rfl⟩,?_⟩
  have h := sum_le_sum (s := univ) fun j _ => (hc j).le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold profile at he'
  linarith

theorem closed_bound {s t : ℝ} {a : Fin n → ℝ} (hs : ∀ j, s-a j ≤ 1)
    (h : atPose s ∈ closure (boSub (scene a) t)) : profile a s ≤ t := by
  by_contra! ht
  obtain ⟨e,he,he'⟩ := budget n (sub_pos.mpr ht)
  have hevent : ∀ᶠ b in 𝓝 (atPose s), ∀ j, ∀ q, legal b q → value s (a j)-e < cost (a j) q :=
    eventually_all.mpr fun j => stable (hs j) (sub_lt_self _ he)
  obtain ⟨b,⟨q,c,⟨hq,rfl⟩,hn⟩,hh⟩ :=
    ((mem_closure_iff_frequently.mp h).and_eventually hevent).exists
  have k := sum_le_sum (s := univ) fun j _ => (hh j (q j) (hq j)).le
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  unfold profile at he'
  linarith

theorem attained {s : ℝ} {a : Fin n → ℝ} (hs : ∀ j, s-a j ≤ 1) :
    (∃ q, scene a (atPose s) q (profile a s)) ↔ ∀ j, s < a j := by
  constructor
  · rintro ⟨q,hq,hc⟩ j
    have hh := (sum_eq_sum_iff_of_le (s := univ) fun i _ => (lower (hs i) (hq i)).1).mp hc.symm
    exact (lower (hs j) (hq j)).2 (hh j (mem_univ _)).symm
  · intro h
    choose q hq he using fun j => (exact_iff (hs j)).mpr (h j)
    exact ⟨q,hq,sum_congr rfl fun i _ => he i⟩

theorem full_profile {s : ℝ} {a : Fin n → ℝ} (hs : ∀ j, s-a j ≤ 1) :
    (∀ t, atPose s ∈ boSub (scene a) t ↔ profile a s < t) ∧
    (∀ t, atPose s ∈ boLower (boSub (scene a)) t ↔ profile a s < t) ∧
    ((∃ q, scene a (atPose s) q (profile a s)) ↔ ∀ j, s < a j) := by
  refine ⟨fun t => ⟨?_,approached hs⟩, fun t => ⟨?_,?_⟩,attained hs⟩
  · rintro ⟨q,c,⟨hq,rfl⟩,ht⟩
    exact lt_of_le_of_lt (sum_le_sum fun i _ => (lower (hs i) (hq i)).1) ht
  · rintro ⟨u,hu,hh⟩
    exact (closed_bound hs hh).trans_lt hu
  · intro ht
    obtain ⟨u,hu,hut⟩ := exists_between ht
    exact ⟨u,hut,subset_closure (approached hs hu)⟩

end OSG.Hinge
