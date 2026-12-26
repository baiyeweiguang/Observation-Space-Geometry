import OSGFull.WheelGraph
import OSGFull.SegmentIdentification
open Matrix OSG.LocalFamily ObsGeom Filter Set
open scoped Topology
noncomputable section
namespace OSG.Wheel
variable {n : ℕ}

def fault (i : N n) (b : Bool) (c : Face) : Prop := i = 0 ∧ b = false ∧ c = .inl 0
instance (i : N n) (b : Bool) (c : Face) : Decidable (fault i b c) := by unfold fault; infer_instance
def twist (s : Model3) (i : N n) (b : Bool) (Q : M3) : Model3 :=
  (fun c j k => if fault i b c then (R s c * Q) j k else s.1 c j k,s.2)

theorem twist_rot (s : Model3) (i : N n) (b : Bool) (Q : M3) (c : Face) :
    R (twist s i b Q) c = if fault i b c then R s c * Q else R s c := by
  split <;> rename_i h <;> ext j k <;> simp [twist,R,h]

theorem twist_one (s : Model3) (i : N n) (b : Bool) : twist s i b 1 = s := by
  refine Prod.ext ?_ rfl
  funext c j k
  simp [twist,R]

theorem closed_mul {A B : M3} (ha : Proper A) (hb : Proper B) : Proper (A*B) := by
  constructor
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ,ha.1,Matrix.mul_one,hb.1]
  · rw [det_mul,ha.2,hb.2,mul_one]

theorem twist_calibrated (s : Model3) (i : N n) (b : Bool) (Q : M3) (hs : calibrated s)
    (hq : Proper Q) : calibrated (twist s i b Q) := by
  intro c
  rw [twist_rot]
  split
  · exact closed_mul (hs c) hq
  · exact hs c

theorem split_side (i g : N n) (h : i ≠ g) (b : Bool) (c : Face) :
    after g (sensor i b c) ↔ (g < i ∨ fault i b c) := by
  rcases c with c | c
  · fin_cases c
    · cases b
      · change after g (i,0) ↔ _
        simp [after,fault]
      · change after g (nxt i,0) ↔ _
        simp [next_side i g h,fault]
    · change after g (i,1) ↔ _
      simp [after,fault]
    · cases b
      · change after g (i,2) ↔ _
        simp [after,fault]
      · change after g (i,3) ↔ _
        simp [after,fault]
  · exact c.elim

theorem preserved (g i : N n) (hi : i ≠ g) (b : Bool)
    (s t : Model3) (Q : M3) (hq : Proper Q)
    (hr : ∀ c, R t c = if after g (sensor i b c) then R s c * Q else R s c)
    (ht : T t = T s) (hp : ∀ j, P t j = if g < i then Qᵀ *ᵥ P s j else P s j) :
    output t = output (twist s i b Q) := by
  apply congrArg picture
  funext e
  change R t e.1 *ᵥ P t e.2 + T t e.1 =
    R (twist s i b Q) e.1 *ᵥ P s e.2 + T s e.1
  rw [hr,ht,hp,twist_rot]
  have h := split_side i g hi b e.1
  by_cases hgi : g < i
  · have hn : ¬fault i b e.1 := by
      intro h'
      rw [h'.1] at hgi
      exact (not_lt_of_ge (Fin.zero_le _)) hgi
    rw [if_pos (h.mpr (.inl hgi)),if_pos hgi,if_neg hn,mulVec_mulVec,Matrix.mul_assoc,
      Matrix.mul_eq_one_comm.mp hq.1,Matrix.mul_one]
  rw [if_neg hgi,if_congr h rfl rfl]
  simp [hgi]

end OSG.Wheel
