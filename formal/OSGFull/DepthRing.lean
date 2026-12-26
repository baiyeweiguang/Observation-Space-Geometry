import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
noncomputable section
open MvPolynomial
namespace OSG.DepthRing
variable {B E D : Type} [CommRing B] [CommRing D]

/-- On each observed edge the variables are the depth, the reciprocal
    depth, and the two measured coordinates. B carries the pose relations. -/
abbrev Index (E : Type) := E × Option (Option (Fin 2))
abbrev Poly (E B : Type) [CommRing B] := MvPolynomial (Index E) B
variable (p : E → Fin 3 → B)

def num (e : E) : Option (Fin 2) → B
  | none => 1
  | some j => p e j.castSucc

def relation : Index E → Poly E B
  | (e,none) => X (e,none) - C (p e 2)
  | (e,some j) => X (e,none) * X (e,some j) - C (num p e j)

def equations : Ideal (Poly E B) := Ideal.span (Set.range (relation p))
abbrev Coord := Poly E B ⧸ equations p
abbrev proj := Ideal.Quotient.mk (equations p)
def coeff : B →+* Coord p := (proj p).comp C
def gen (i : Index E) := proj p (X i)

theorem vanishes (i : Index E) : proj p (relation p i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem depth (e : E) : gen p (e,none) = coeff p (p e 2) := by
  have h := vanishes p (e,none)
  rw [relation,map_sub,sub_eq_zero] at h
  exact h

theorem pinhole (e : E) (j : Option (Fin 2)) :
    coeff p (p e 2) * gen p (e,some j) = coeff p (num p e j) := by
  rw [← depth]
  have h := vanishes p (e,some j)
  rw [relation,map_sub,sub_eq_zero,map_mul] at h
  exact h

theorem depth_unit (e : E) : IsUnit (coeff p (p e 2)) :=
  isUnit_iff_exists_inv.mpr ⟨gen p (e,some none),by rw [pinhole,num,map_one]⟩

theorem ext {f g : Coord p →+* D} (h : ∀ a, f (coeff p a) = g (coeff p a)) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  refine MvPolynomial.ringHom_ext h ?_
  rintro ⟨e,_|j⟩
  · change f (gen p (e,none)) = g (gen p (e,none))
    rw [depth,h]
  · change f (gen p (e,some j)) = g (gen p (e,some j))
    apply ((depth_unit p e).map f).mul_right_inj.mp
    rw [← map_mul,pinhole,h,h,← map_mul,pinhole]

variable [Fintype E]
def denom := ∏ e, p e 2

theorem unit_product : IsUnit (coeff p (denom p)) := by
  rw [denom,map_prod,IsUnit.prod_iff]
  exact fun e _ => depth_unit p e

theorem invert (g : B →+* D) (h : IsUnit (g (denom p))) (e : E) :
    ∃ r, g (p e 2)*r = 1 := by
  rw [denom,map_prod,IsUnit.prod_iff] at h
  exact isUnit_iff_exists_inv.mp (h e (Finset.mem_univ _))

theorem lift (g : B →+* D) (h : IsUnit (g (denom p))) :
    ∃ f : Coord p →+* D, ∀ a, f (coeff p a) = g a := by
  let r := fun e => (invert p g h e).choose
  let u : Index E → D := fun i => match i.2 with
    | none => g (p i.1 2)
    | some j => r i.1 * g (num p i.1 j)
  let φ := eval₂Hom g u
  have hk : equations p ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨e,_|j⟩,rfl⟩
    · rw [SetLike.mem_coe,RingHom.mem_ker,relation,map_sub,sub_eq_zero]
      simp [φ,u]
    · rw [SetLike.mem_coe,RingHom.mem_ker,relation,map_sub,sub_eq_zero,map_mul]
      have ht : g (p e 2) * r e = 1 := (invert p g h e).choose_spec
      simp [φ,u,← mul_assoc,ht]
  refine ⟨Ideal.Quotient.lift _ φ (fun _ ha => RingHom.mem_ker.mp (hk ha)),fun a => ?_⟩
  exact eval₂Hom_C _ _ _

end OSG.DepthRing
