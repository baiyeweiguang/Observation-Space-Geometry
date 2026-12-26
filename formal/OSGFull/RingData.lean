import OSGFull.RigidLimit
noncomputable section
open Matrix ObsGeom Filter Set
open scoped Topology
namespace OSG.Ring
variable {n : ℕ}
abbrev Data (n : ℕ) := Fin n → Fin 6 → Bool → V3
abbrev Wits (n : ℕ) := Fin n → (Fin 3 → V3) × V3
def d : Fin 6 → V3 := ![axis3 0,axis3 1,axis3 2,axis3 0+axis3 1,axis3 0+axis3 2,axis3 1+axis3 2]
def W := rayBasis

theorem listed (v : V3) (h : test v) : ∃ j, v = d j := by
  rcases h with ⟨i,rfl⟩|⟨i,j,hij,rfl⟩
  · fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨3,add_comm _ _⟩ | exact ⟨4,add_comm _ _⟩ | exact ⟨5,add_comm _ _⟩

def normRay (v : V3) := (v 2)⁻¹ • v
def target (Q : Fin n → M3) : Data n := fun i j b =>
  normRay (if b then Q i *ᵥ (W *ᵥ d j) else W *ᵥ d j)

def roll (Q : M3) := Proper Q ∧ ∀ x, (Q *ᵥ x) 2 = x 2

theorem positive (j : Fin 6) : 0 < (W *ᵥ d j) 2 := by
  fin_cases j
  · exact basis_checked.2.1 0
  · exact basis_checked.2.1 1
  · exact basis_checked.2.1 2
  · exact basis_checked.2.2 0 1
  · exact basis_checked.2.2 0 2
  · exact basis_checked.2.2 1 2

def prefixR (Q : Fin n → M3) : ℕ → M3
  | 0 => 1
  | k+1 => if h : k < n then Q ⟨k,h⟩ * prefixR Q k else prefixR Q k

theorem prefix_proper (Q : Fin n → M3) (h : ∀ i, Proper (Q i)) (j) : Proper (prefixR Q j) := by
  induction j with
  | zero => simp [prefixR,Proper]
  | succ j ih =>
    rw [prefixR]
    split
    · exact Pose.product _ _ (h _) ih
    · exact ih

def legal (Y : Data n) :=
  ∃ (U : ℕ → M3) (C : ℕ → V3), (∀ j, Proper (U j)) ∧ U n=U 0 ∧ C n=C 0 ∧
    ∀ (i : Fin n) (j : Fin 6), ∃ (X : V3) (a b : ℝ), 0 < a ∧ 0 < b ∧
      Y i j false 2 = 1 ∧ Y i j true 2 = 1 ∧
      U i *ᵥ (X-C i) = a • Y i j false ∧ U (i.val+1) *ᵥ (X-C (i.val+1)) = b • Y i j true

theorem exact_fit (Q : Fin n → M3) (hq : ∀ i, roll (Q i)) (hc : prefixR Q n = 1) :
    legal (target Q) := by
  let U := prefixR Q
  have hu := prefix_proper Q (fun i => (hq i).1)
  refine ⟨U,fun _ => 0,hu,hc,rfl,fun i j => ?_⟩
  let x := W *ᵥ d j
  have hp : 0 < x 2 := positive j
  have hq' : 0 < (Q i *ᵥ x) 2 := by rw [(hq i).2];exact hp
  have he : U (i.val+1) = Q i * U i := by simp [U,prefixR,i.isLt]
  refine ⟨(U i)ᵀ *ᵥ x,x 2,(Q i *ᵥ x) 2,hp,hq',?_,?_,?_,?_⟩
  · change normRay x 2 = 1
    simp [normRay,hp.ne']
  · change normRay (Q i *ᵥ x) 2 = 1
    simp [normRay,hq'.ne']
  · change U i *ᵥ (_ - 0) = x 2 • normRay x
    rw [sub_zero,mulVec_mulVec,Matrix.mul_eq_one_comm.mp (hu _).1,one_mulVec,normRay,
      smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  · change U (i.val+1) *ᵥ (_ - 0) = _ • normRay (Q i *ᵥ x)
    rw [sub_zero,he,← mulVec_mulVec,mulVec_mulVec _ (U i),Matrix.mul_eq_one_comm.mp (hu _).1,
      one_mulVec,normRay,smul_smul,mul_inv_cancel₀ hq'.ne',one_smul]

def rel (z : Wits n) (i : Fin n) := Matrix.of (z i).1
def relaxed (Y : Data n) (z : Wits n) : Prop :=
  prefixR (rel z) n = 1 ∧ ∀ i, Proper (rel z i) ∧ (z i).2 ⬝ᵥ (z i).2 = 1 ∧
    ∀ j, aligned (z i).2 (rel z i *ᵥ Y i j false) (Y i j true)

theorem direction (v : V3) : ∃ h : V3, h ⬝ᵥ h = 1 ∧ h ⨯₃ v = 0 := by
  by_cases hv : v = 0
  · exact ⟨axis3 0,by simp [axis3],by simp [hv]⟩
  let k := Real.sqrt (v ⬝ᵥ v)
  have hp : 0 < k := Real.sqrt_pos.2 (dot_nonzero3 v hv)
  have hs : k^2 = v ⬝ᵥ v := Real.sq_sqrt (dot_nonzero3 v hv).le
  refine ⟨k⁻¹ • v,?_,by rw [map_smul,LinearMap.smul_apply,cross_self,smul_zero]⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hs]
  field_simp

theorem physical (h a b t : V3) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : h ⨯₃ t = 0) (he : u • a + t = v • b) : aligned h a b := by
  have e := congrArg (fun x => h ⨯₃ x) he
  simp only [map_add,map_smul,ht,add_zero] at e
  have ha : h ⨯₃ a = (u⁻¹*v) • (h ⨯₃ b) := by
    rw [← smul_smul,← e,smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
  unfold aligned
  rw [ha,dotProduct_smul,smul_dotProduct,dot_cross_self,smul_zero,smul_eq_mul]
  exact ⟨rfl,mul_nonneg (mul_pos (inv_pos.mpr hu) hv).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)⟩

theorem relax (Y : Data n) (hy : legal Y) : ∃ z, relaxed Y z := by
  obtain ⟨U,C,hU,hc,_,obs⟩ := hy
  let R := fun i : Fin n => U (i.val+1)*(U i)ᵀ
  let t := fun i : Fin n => U (i.val+1) *ᵥ (C i-C (i.val+1))
  choose h hh he using fun i => direction (t i)
  let z : Wits n := fun i => (Matrix.of.symm (R i),h i)
  have eq (j : ℕ) (hj : j ≤ n) : prefixR R j = U j * (U 0)ᵀ := by
    induction j with
    | zero => exact (Matrix.mul_eq_one_comm.mp (hU _).1).symm
    | succ j ih =>
      rw [prefixR,dif_pos (show j<n from hj),ih (by omega)]
      simp only [R,Matrix.mul_assoc,← Matrix.mul_assoc (U j)ᵀ (U j),(hU j).1,Matrix.one_mul]
  refine ⟨z,?_,fun i => ⟨Pose.product _ _ (hU _) (proper_transpose (hU _)),hh i,fun j => ?_⟩⟩
  · change prefixR R n = 1
    rw [eq n le_rfl,hc,Matrix.mul_eq_one_comm.mp (hU _).1]
  · obtain ⟨X,a,b,ha,hb,_,_,h1,h2⟩ := obs i j
    refine physical _ _ _ _ ha hb (he i) ?_
    change a • (R i *ᵥ Y i j false) + t i = b • Y i j true
    rw [← mulVec_smul,← h1,← h2]
    unfold R t
    rw [← mulVec_mulVec,mulVec_mulVec _ (U i)ᵀ,(hU _).1,one_mulVec,← mulVec_add,sub_add_sub_cancel]
end OSG.Ring
