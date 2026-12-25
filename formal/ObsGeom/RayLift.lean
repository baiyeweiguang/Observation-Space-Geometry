import ObsGeom.RayTransport
/-! Arbitrary incidence patterns, with arbitrary rotations or a restricted
set of world-from-camera rotations. Links only have to connect each fibre. -/
noncomputable section
namespace ObsGeom
open Matrix RayChart
variable {E I J T : Type*}

def spansFibre (c : E → I) (L : E → E → Prop) : Prop :=
  (∀ e f, L e f → c e = c f) ∧ ∀ e f, c e = c f → Relation.EqvGen L e f

theorem star_spans (c : E → I) (r : E → E) (hc : ∀ e, c (r e) = c e)
    (hr : ∀ e f, c e = c f → r e = r f) : spansFibre c (fun e f => f = r e) := by
  refine ⟨fun e f h => by rw [h,hc],fun e f h => ?_⟩
  exact .trans _ _ _ (.rel _ _ rfl) (.symm _ _ (.rel _ _ (hr _ _ h)))

theorem along_fibre {c : E → I} {L : E → E → Prop} (h : spansFibre c L)
    {v : E → T} (a : ∀ e f, L e f → v e = v f) (e f : E) (eq : c e = c f) :
    v e = v f := by
  have r := h.2 e f eq
  clear eq
  induction r with
  | rel x y hr => exact a x y hr
  | refl => rfl
  | symm _ _ _ ht => exact ht.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

theorem descend_fibre (c : E → I) (v : E → T) (d : T) (P : T → Prop)
    (hd : P d) (hp : ∀ e, P (v e)) (h : ∀ e f, c e = c f → v e = v f) :
    ∃ g : I → T, (∀ i, P (g i)) ∧ ∀ e, g (c e) = v e := by
  have aux (i : I) : ∃ t, P t ∧ ∀ e, c e = i → t = v e := by
    by_cases hi : ∃ e, c e = i
    · obtain ⟨f,hf⟩ := hi
      exact ⟨v f,hp f,fun e he => h f e (hf.trans he.symm)⟩
    · exact ⟨d,hd,fun e he => (hi ⟨e,he⟩).elim⟩
  choose g hg hw using aux
  exact ⟨g,hg,fun e => hw _ e rfl⟩

def restrictedImage (S : M3 → Prop) (c : E → I) (p : E → J) (u v : E → ℝ) : Prop :=
  ∃ U : I → M3, (∀ i, Proper (U i) ∧ S (U i)) ∧ ∃ C : I → V3, ∃ X : J → V3,
    ∀ e, ∃ z : ℝ, 0 < z ∧ X (p e) = z • (U (c e) *ᵥ ![u e,v e,1]) + C (c e)

def localLinks (S : M3 → Prop) (L K : E → E → Prop) (u v : E → ℝ) : Prop :=
  ∃ a : E → RayChart, (∀ e, S (a e).rot) ∧
    (∀ e f, L e f → ∃ g, joins (a e) (a f) g ∧ g.rot = 1 ∧ g.shift = 0) ∧
    (∀ e f, K e f → ∃ g, joins (a e) (a f) g ∧
      (![u e,v e,1] : V3) = g.act ![u f,v f,1])

theorem links_iff (S : M3 → Prop) (hs : S 1) (c : E → I) (p : E → J)
    (L K : E → E → Prop) (hc : spansFibre c L) (hp : spansFibre p K) (u v : E → ℝ) :
    localLinks S L K u v ↔ restrictedImage S c p u v := by
  constructor
  · rintro ⟨a,hs',hl,hk⟩
    have cam (e f) (h : L e f) : (a e).rot = (a f).rot ∧ (a e).shift = (a f).shift := by
      obtain ⟨_,hg,he⟩ := hl e f h
      exact (joins_cam hg).mp he
    obtain ⟨U,hU,hr⟩ := descend_fibre c (fun e => (a e).rot) 1
      (fun r => Proper r ∧ S r) ⟨⟨by simp,by simp⟩,hs⟩
      (fun e => ⟨(a e).hr,hs' e⟩) (along_fibre hc (fun e f he => (cam e f he).1))
    obtain ⟨C,_,ht⟩ := descend_fibre c (fun e => (a e).shift) 0 (fun _ => True) trivial
      (fun _ => trivial) (along_fibre hc (fun e f he => (cam e f he).2))
    let w (e : E) := (a e).act ![u e,v e,1]
    have pt (e f) (h : K e f) : w e = w f := by
      obtain ⟨_,hg,he⟩ := hk e f h
      exact (joins_pt hg _ _).mp he
    obtain ⟨X,_,hw⟩ := descend_fibre p w 0 (fun _ => True) trivial (fun _ => trivial)
      (along_fibre hp pt)
    refine ⟨U,hU,C,X,fun e => ⟨_,(a e).hp,?_⟩⟩
    rw [hr,ht,hw]; rfl
  · rintro ⟨U,hU,C,X,h⟩
    choose z hz he using h
    let a (e : E) : RayChart := ⟨z e,U (c e),C (c e),hz e,(hU _).1⟩
    refine ⟨a,fun _ => (hU _).2,?_,?_⟩
    · intro e f h
      refine ⟨_,link_joins (a e) (a f),(joins_cam (link_joins _ _)).mpr ?_⟩
      simp [a,hc.1 e f h]
    · intro e f h
      refine ⟨_,link_joins (a e) (a f),(joins_pt (link_joins _ _) _ _).mpr ?_⟩
      exact (he e).symm.trans ((congrArg X (hp.1 e f h)).trans (he f))

theorem links_pinhole (c : E → I) (p : E → J) (L K : E → E → Prop)
    (hc : spansFibre c L) (hp : spansFibre p K) (u v : E → ℝ) :
    localLinks (fun _ => True) L K u v ↔ calibratedImage c p u v := by
  rw [links_iff _ trivial c p _ _ hc hp,full_motion_kernel]
  constructor
  · rintro ⟨U,hU,C,X,h⟩
    choose z hz he using h
    let F (e : E) := z e • U (c e)
    refine ⟨F,(frameCone_iff _ _).mpr ⟨U,fun i => (hU i).1,fun e => ⟨_,hz e,rfl⟩⟩,
      (cycle_kernel _ _ _ _ _).mpr ⟨C,X,fun e => ?_⟩⟩
    rw [he,add_sub_cancel_right]; exact (smul_mulVec _ _ _).symm
  · rintro ⟨F,hf,h⟩
    obtain ⟨U,hU,hu⟩ := (frameCone_iff _ _).mp hf
    obtain ⟨C,X,he⟩ := (cycle_kernel _ _ _ _ _).mp h
    refine ⟨U,fun i => ⟨hU i,trivial⟩,C,X,fun e => ?_⟩
    obtain ⟨z,hz,hF⟩ := hu e
    refine ⟨z,hz,?_⟩
    rw [← sub_eq_iff_eq_add,he,hF,smul_mulVec]
end ObsGeom
