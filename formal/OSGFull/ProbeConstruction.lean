import OSGFull.ProbeReferences
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {C P : Type} {K : C → Camera} {L : P → V3} {a b : Camera}

theorem References.base_tracks (h : References K L a b) :
    ∃ X : Tracks, Seen a b X ∧ Eight (pairScene a b X) := by
  apply private_tracks h.ha h.hb
  · intro he
    have hh : axis b = axis a := congrFun h.rotation 2
    rw [hh] at he
    have hx := congrArg (fun z => axis a ⬝ᵥ z) he
    dsimp only at hx
    rw [dotProduct_neg,axis_one h.ha] at hx
    linarith
  · rw [h.baseline]
    exact le_rfl
  · intro he
    have hv := h.baseline
    rw [he,view,sub_self,mulVec_zero] at hv
    exact zero_ne_one (congrFun hv 0)

theorem References.attached_tracks (h : References K L a b)
    (hk : ∀ i, Proper (K i).1) (i : C) (j : Bool) :
    ∃ X : Tracks, Seen (other a b j) (K i) X ∧ Eight (pairScene (other a b j) (K i) X) := by
  have hr : (other a b j).1 = a.1 := by cases j; exact rfl; exact h.rotation
  have hn : Proper (other a b j).1 := by rw [hr]; exact h.ha
  have he : axis (other a b j) = axis a := congrFun hr 2
  apply private_tracks hn (hk i) (he.trans_ne (h.avoids i)) (h.centers i j).le
  intro hx
  have hz := h.centers i j
  rw [hx,view,sub_self,mulVec_zero,Pi.zero_apply] at hz
  exact lt_irrefl _ hz

theorem References.not_on_line (h : References K L a b) {x : V3} (hx : 0 < view a x 2) :
    view a x ⨯₃ (view a x - view a b.2) ≠ 0 := by
  rw [h.baseline,map_sub,cross_self,zero_sub,neg_ne_zero]
  intro he
  have h1 := congrFun he 1
  simp [cross_apply] at h1
  exact hx.ne' h1

def install (K : C → Camera) (L : P → V3) (b : Camera)
    (X : Tracks) (Y : C → Bool → Tracks) : World C P :=
  (placement b.1 b.2 X,fun i => (placement (K i).1 (K i).2 (Y i false),Y i true),L)

def boundary (w : World C P) : (C → Camera) × (P → V3) :=
  (fun i => camera (w.2.1 i).1,w.2.2)

theorem construct [Finite C] [Finite P] (K : C → Camera) (L : P → V3)
    (hk : ∀ i, Proper (K i).1) :
    ∃ a : Camera, ∃ w : World C P, boundary w = (K,L) ∧ Admissible a w ∧ Test (inFrame a w) := by
  obtain ⟨a,b,h⟩ := references_exist K L
  obtain ⟨X,hX,hX'⟩ := h.base_tracks
  choose Y hY hY' using h.attached_tracks hk
  let w := install K L b X Y
  have hp (i : C) (j : Bool) : privateAt w i j = Y i j := by cases j <;> rfl
  have ha : Admissible a w := by
    refine ⟨hX,fun i j => ?_,fun j b => h.landmarks j b⟩
    rw [hp]
    exact hY i j
  refine ⟨a,w,rfl,ha,hX',fun i j => ?_,(physical_frame ha).points,
    fun i => h.not_on_line (h.centers i false),fun j => h.not_on_line (h.landmarks j false)⟩
  rw [side_inFrame h.ha,hp]
  exact hY' i j

end OSG.Probe
