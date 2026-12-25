import ObsGeom.FrameCone
import ObsGeom.BoundaryCost
/-! Linear synthesis followed by a lower envelope. A strict query handles
    infima even when minimizers are absent. -/
noncomputable section
namespace ObsGeom
open Finset
variable {I J K X Y : Type*} [Fintype I] [Fintype J] [Fintype K]

def saEval (a x : I → ℝ) := ∑ i, a i * x i

def saBelow (A : Set (I → ℝ)) (x : I → ℝ) (t : ℝ) :=
  ∃ a ∈ A, saEval a x < t

def saSum (A B : Set (I → ℝ)) : Set (I → ℝ) :=
  {c | ∃ a ∈ A, ∃ b ∈ B, c = a+b}

def saOuter (x : I → ℝ) (y : J → ℝ) (p : I × J) := x p.1 * y p.2

def saContract (a : I × J → ℝ) (y : J → ℝ) (i : I) :=
  ∑ j, a (i,j) * y j

def saHide (A : Set (I × J → ℝ)) (g : Y → J → ℝ) : Set (I → ℝ) :=
  {c | ∃ a ∈ A, ∃ u, c = saContract a (g u)}

theorem sa_add (a b x : I → ℝ) :
    saEval (a+b) x = saEval a x + saEval b x := by
  simp [saEval,add_mul,sum_add_distrib]

theorem sa_merge (A B : Set (I → ℝ)) (x : I → ℝ) (t : ℝ) :
    saBelow (saSum A B) x t ↔ ∃ u v, u+v < t ∧ saBelow A x u ∧ saBelow B x v := by
  constructor
  · rintro ⟨c,⟨a,ha,b,hb,rfl⟩,h⟩
    rw [sa_add] at h
    let e := (t-saEval a x-saEval b x)/3
    refine ⟨saEval a x+e,saEval b x+e,?_,⟨a,ha,?_⟩,⟨b,hb,?_⟩⟩ <;>
      dsimp [e] <;> linarith
  · rintro ⟨u,v,h,⟨a,ha,hu⟩,⟨b,hb,hv⟩⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,by rw [sa_add]; linarith⟩

theorem sa_tensor (a : I × J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    saEval (saContract a y) x = saEval a (saOuter x y) := by
  unfold saEval saContract saOuter
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem sa_hidden (A : Set (I × J → ℝ)) (g : Y → J → ℝ) (x : I → ℝ) (t : ℝ) :
    saBelow (saHide A g) x t ↔ ∃ u, saBelow A (saOuter x (g u)) t := by
  constructor
  · rintro ⟨c,⟨a,ha,u,rfl⟩,h⟩
    exact ⟨u,a,ha,by rwa [← sa_tensor]⟩
  · rintro ⟨u,a,ha,h⟩
    exact ⟨_,⟨a,ha,u,rfl⟩,by rwa [sa_tensor]⟩

omit [Fintype I] in
theorem sa_distribute (a b : I × J → ℝ) (y : J → ℝ) :
    saContract (a+b) y = saContract a y + saContract b y := by
  funext i
  simp [saContract,add_mul,sum_add_distrib]

omit [Fintype I] in
theorem sa_chain (a : (I × J) × K → ℝ) (y : J → ℝ) (z : K → ℝ) :
    saContract (saContract a z) y =
      saContract (I:=I) (J:=J × K) (fun p => a ((p.1,p.2.1),p.2.2)) (saOuter y z) := by
  funext i
  unfold saContract saOuter
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  ring

theorem sa_convex (A : Set (I → ℝ)) (a : K → I → ℝ) (w : K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hn : ∑ k, w k = 1) (ha : ∀ k, a k ∈ A)
    (x : I → ℝ) (t : ℝ) (h : saEval (fun i => ∑ k, w k*a k i) x < t) :
    saBelow A x t := by
  have he : saEval (fun i => ∑ k, w k*a k i) x = ∑ k, w k*saEval (a k) x := by
    unfold saEval
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    simp [mul_assoc]
  rw [he] at h
  by_contra hn'
  have hu : ∀ k, t ≤ saEval (a k) x := by
    intro k
    exact le_of_not_gt (fun hh => hn' ⟨a k,ha k,hh⟩)
  apply (not_le.mpr h)
  calc
    t = ∑ k, w k*t := by rw [← sum_mul,hn,one_mul]
    _ ≤ _ := sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hu k) (hw k))

/-- Product structure constants, e.g. Gaunt coefficients or trigonometric
    product-to-sum. The identity for the chosen basis is an explicit premise. -/
theorem sa_product (M : I → J → K → ℝ) (x : I → ℝ) (y : J → ℝ) (z : K → ℝ)
    (law : ∀ i j, saEval (M i j) z = x i * y j) (a : I → ℝ) (b : J → ℝ) :
    saEval (fun k => ∑ i, ∑ j, a i*b j*M i j k) z = saEval a x * saEval b y := by
  unfold saEval
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  calc
    _ = a i*b j * saEval (M i j) z := by simp [saEval,mul_sum,mul_assoc]
    _ = _ := by rw [law]; ring

end ObsGeom
