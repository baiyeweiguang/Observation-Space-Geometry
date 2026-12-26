import OSGPath.Chains
import Mathlib.Tactic.FinCases
noncomputable section
open Matrix ObsGeom
namespace OSG.Scalars
abbrev I := Fin 3
abbrev IJ := I × I
abbrev Field := Unit ⊕ IJ ⊕ IJ ⊕ I ⊕ Unit ⊕ Unit ⊕ I
abbrev Valid := Unit ⊕ Unit ⊕ IJ ⊕ I ⊕ Unit ⊕ IJ
abbrev Join := Unit ⊕ IJ ⊕ I
abbrev Pin := IJ ⊕ I
abbrev Assign (V : Type) := V → ℝ

inductive Quad {V : Type} : (Assign V → ℝ) → Prop
  | const (x : ℝ) : Quad (fun _ => x)
  | atom (i : V) : Quad (fun z => z i)
  | pair (i j : V) : Quad (fun z => z i * z j)
  | add {f g} : Quad f → Quad g → Quad (fun z => f z + g z)
  | sub {f g} : Quad f → Quad g → Quad (fun z => f z - g z)

variable {V : Type}

def raw (a : Field → V) (z : Assign V) : RawChart :=
  ⟨z (.inl () |> a),Matrix.of fun i j => z (a (.inr (.inl (i,j)))),
    Matrix.of fun i j => z (a (.inr (.inr (.inl (i,j))))),
    fun i => z (a (.inr (.inr (.inr (.inl i)))))⟩

def aux (a : Field → V) (z : Assign V) : ℝ × ℝ × V3 :=
  ⟨z (a (.inr (.inr (.inr (.inr (.inl ())))))),
   z (a (.inr (.inr (.inr (.inr (.inr (.inl ()))))))),
   fun i => z (a (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

def pack (r : RawChart) (x : ℝ × ℝ × V3) : Assign Field :=
  Sum.elim (fun _ => r.s) (Sum.elim (fun p => r.U p.1 p.2)
    (Sum.elim (fun p => r.A p.1 p.2) (Sum.elim r.t
      (Sum.elim (fun _ => x.1) (Sum.elim (fun _ => x.2.1) x.2.2)))))

def valid (r : RawChart) (x : ℝ × ℝ × V3) : Valid → ℝ :=
  Sum.elim (fun _ => r.s - x.1*x.1) (Sum.elim (fun _ => x.1*x.2.1 - 1)
    (Sum.elim (fun p => (r.Uᵀ*r.U) p.1 p.2 - (1:M3) p.1 p.2)
      (Sum.elim (fun i => x.2.2 i - (r.U 1 ⨯₃ r.U 2) i)
        (Sum.elim (fun _ => r.U 0 ⬝ᵥ x.2.2 - 1)
          (fun p => r.A p.1 p.2 - r.s * r.U p.1 p.2)))))

def joined (r s g : RawChart) : Join → ℝ :=
  Sum.elim (fun _ => s.s - r.s*g.s) (Sum.elim
    (fun p => s.U p.1 p.2 - (r.U*g.U) p.1 p.2) (fun i => s.t i - qApply r g.t i))

def pinned (r : RawChart) : Pin → ℝ :=
  Sum.elim (fun p => r.U p.1 p.2 - (1:M3) p.1 p.2) r.t

def ray (x y u v : ℝ) (r : RawChart) (i : I) :=
  (![x,y,1] : V3) i - qApply r ![u,v,1] i

theorem valid_iff (r : RawChart) : (∃ x, ∀ i, valid r x i = 0) ↔ qValid r := by
  simp only [valid,Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr,forall_const,sub_eq_zero]
  constructor
  · rintro ⟨⟨h,k,w⟩,a,b,c,d,e,f⟩
    exact ⟨⟨h,k,by rw [sq];exact a,b⟩,Matrix.ext c,⟨w,funext d,e⟩,Matrix.ext f⟩
  · rintro ⟨⟨h,k,a,b⟩,c,⟨w,d,e⟩,f⟩
    rw [sq] at a
    exact ⟨(h,k,w),a,b,fun i j => congrArg (fun M : M3 => M i j) c,congrFun d,e,
      fun i j => congrArg (fun M : M3 => M i j) f⟩

theorem join_iff (r s g : RawChart) : (∀ i, joined r s g i = 0) ↔ qJoin r s g := by
  simp only [joined,Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr,forall_const,sub_eq_zero]
  exact ⟨fun h => ⟨h.1,Matrix.ext h.2.1,funext h.2.2⟩,fun h =>
    ⟨h.1,fun i j => congrArg (fun M : M3 => M i j) h.2.1,congrFun h.2.2⟩⟩

theorem pin_iff (r : RawChart) : (∀ i, pinned r i = 0) ↔ r.U = 1 ∧ r.t = 0 := by
  simp only [pinned,Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr,sub_eq_zero]
  exact ⟨fun h => ⟨Matrix.ext h.1,funext h.2⟩,fun h =>
    ⟨fun i j => congrArg (fun M : M3 => M i j) h.1,congrFun h.2⟩⟩

theorem ray_iff (x y u v : ℝ) (r : RawChart) :
    (∀ i, ray x y u v r i = 0) ↔ (![x,y,1] : V3) = qApply r ![u,v,1] := by
  simp only [ray,sub_eq_zero,funext_iff]

theorem valid_quad (a : Field → V) (i : Valid) :
    Quad (fun z => valid (raw a z) (aux a z) i) := by
  rcases i with _|(_|(⟨j,l⟩|(j|(_|⟨j,l⟩))))
  · exact .sub (.atom _) (.pair _ _)
  · exact .sub (.pair _ _) (.const _)
  · simp only [valid,Sum.elim_inr,Sum.elim_inl,Matrix.mul_apply,Fin.sum_univ_three]
    exact .sub (.add (.add (.pair _ _) (.pair _ _)) (.pair _ _)) (.const _)
  · fin_cases j <;> exact .sub (.atom _) (.sub (.pair _ _) (.pair _ _))
  · simp only [valid,Sum.elim_inr,Sum.elim_inl,dotProduct,Fin.sum_univ_three]
    exact .sub (.add (.add (.pair _ _) (.pair _ _)) (.pair _ _)) (.const _)
  · exact .sub (.atom _) (.pair _ _)

theorem join_quad (a b g : Field → V) (i : Join) :
    Quad (fun z => joined (raw a z) (raw b z) (raw g z) i) := by
  rcases i with _|(⟨j,l⟩|j)
  · exact .sub (.atom _) (.pair _ _)
  · simp only [joined,Sum.elim_inr,Sum.elim_inl,Matrix.mul_apply,Fin.sum_univ_three]
    exact .sub (.atom _) (.add (.add (.pair _ _) (.pair _ _)) (.pair _ _))
  · simp only [joined,Sum.elim_inr,qApply,Pi.add_apply,mulVec,dotProduct,Fin.sum_univ_three]
    exact .sub (.atom _) (.add (.add (.add (.pair _ _) (.pair _ _)) (.pair _ _)) (.atom _))

theorem pin_quad (a : Field → V) (i : Pin) :
    Quad (fun z => pinned (raw a z) i) := by
  rcases i with ⟨j,l⟩|j
  · exact .sub (.atom _) (.const _)
  · exact .atom _

theorem ray_quad (a : Field → V) (x y u v : V) (i : I) :
    Quad (fun z => ray (z x) (z y) (z u) (z v) (raw a z) i) := by
  simp only [ray,qApply,Pi.add_apply,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two,
    Matrix.cons_val_one,Matrix.cons_val_zero,show ∀ q : ℝ, vecHead (vecTail ![q,(1:ℝ)]) = 1 from fun _ => rfl,mul_one]
  apply Quad.sub
  · fin_cases i
    · exact .atom _
    · exact .atom _
    · exact .const _
  · exact .add (.add (.add (.pair _ _) (.pair _ _)) (.atom _)) (.atom _)
end OSG.Scalars
