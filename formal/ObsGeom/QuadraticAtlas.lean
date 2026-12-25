import ObsGeom.RayLift
import Mathlib.Data.Real.Sqrt
/-! All equalities in qValid, qJoin and qApply have degree at most two.
No division, determinant or strict inequality occurs among the generators. -/
noncomputable section
namespace ObsGeom
open Matrix RayChart

structure RawChart where
  s : ℝ
  U : M3
  A : M3
  t : V3

def qValid (a : RawChart) : Prop :=
  (∃ v w : ℝ, a.s = v^2 ∧ v*w = 1) ∧ a.Uᵀ * a.U = 1 ∧
  (∃ h : V3, h = a.U 1 ⨯₃ a.U 2 ∧ a.U 0 ⬝ᵥ h = 1) ∧ a.A = a.s • a.U

def qApply (a : RawChart) (x : V3) : V3 := a.A *ᵥ x + a.t
def qJoin (a b g : RawChart) : Prop :=
  b.s = a.s*g.s ∧ b.U = a.U * g.U ∧ b.t = qApply a g.t

def packed (a : RayChart) : RawChart := ⟨a.scale,a.rot,a.scale • a.rot,a.shift⟩

theorem square_unit (s : ℝ) : (∃ v w : ℝ, s = v^2 ∧ v*w = 1) ↔ 0 < s := by
  constructor
  · rintro ⟨v,w,rfl,h⟩
    exact sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one h)
  · intro h
    exact ⟨√s,(√s)⁻¹,(Real.sq_sqrt h.le).symm,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'⟩

theorem rows_volume (U : M3) : U 0 ⬝ᵥ (U 1 ⨯₃ U 2) = U.det := by
  rw [triple_product_eq_det]
  congr 1
  ext i j; fin_cases i <;> rfl

theorem q_decode (a : RawChart) : qValid a ↔ ∃ b, a = packed b := by
  unfold qValid
  rw [square_unit]
  constructor
  · rintro ⟨hs,hu,⟨h,rfl,hv⟩,ha⟩
    rw [rows_volume] at hv
    refine ⟨⟨a.s,a.U,a.t,hs,hu,hv⟩,?_⟩
    cases a; simp_all [packed]
  · rintro ⟨b,rfl⟩
    exact ⟨b.hp,b.hr.1,⟨_,rfl,(rows_volume b.rot).trans b.hr.2⟩,rfl⟩

theorem q_apply (a : RayChart) (x : V3) : qApply (packed a) x = a.act x := by
  simp [qApply,packed,act,smul_mulVec]

theorem q_join (a b g : RayChart) : qJoin (packed a) (packed b) (packed g) ↔ joins a b g := by
  unfold qJoin
  rw [q_apply]
  rfl

variable {E I J : Type*}
def quadAtlas (S : M3 → Prop) (L K : E → E → Prop) (u v : E → ℝ) : Prop :=
  ∃ a : E → RawChart, (∀ e, qValid (a e)) ∧ (∀ e, S (a e).U) ∧
    (∀ e f, L e f → ∃ g, qValid g ∧ qJoin (a e) (a f) g ∧ g.U = 1 ∧ g.t = 0) ∧
    (∀ e f, K e f → ∃ g, qValid g ∧ qJoin (a e) (a f) g ∧
      (![u e,v e,1] : V3) = qApply g ![u f,v f,1])

theorem quad_links (S : M3 → Prop) (L K : E → E → Prop) (u v : E → ℝ) :
    quadAtlas S L K u v ↔ localLinks S L K u v := by
  constructor
  · rintro ⟨a,ha,hs,hc,hp⟩
    choose b hb using fun e => (q_decode _).mp (ha e)
    have eq : a = fun e => packed (b e) := funext hb
    subst a
    refine ⟨b,hs,?_,?_⟩
    · intro e f h
      obtain ⟨g,hg,hq,hw⟩ := hc e f h
      obtain ⟨r,rfl⟩ := (q_decode _).mp hg
      exact ⟨r,(q_join _ _ _).mp hq,hw⟩
    · intro e f h
      obtain ⟨g,hg,hq,hw⟩ := hp e f h
      obtain ⟨r,rfl⟩ := (q_decode _).mp hg
      rw [q_apply] at hw
      exact ⟨r,(q_join _ _ _).mp hq,hw⟩
  · rintro ⟨a,hs,hc,hp⟩
    refine ⟨fun e => packed (a e),fun _ => (q_decode _).mpr ⟨_,rfl⟩,hs,?_,?_⟩
    · intro e f h
      obtain ⟨g,hg,hw⟩ := hc e f h
      exact ⟨packed g,(q_decode _).mpr ⟨_,rfl⟩,(q_join _ _ _).mpr hg,hw⟩
    · intro e f h
      obtain ⟨g,hg,hw⟩ := hp e f h
      exact ⟨packed g,(q_decode _).mpr ⟨_,rfl⟩,(q_join _ _ _).mpr hg,
        hw.trans (q_apply g _).symm⟩

theorem quadratic_pinhole (c : E → I) (p : E → J) (L K : E → E → Prop)
    (hc : spansFibre c L) (hp : spansFibre p K) (u v : E → ℝ) :
    quadAtlas (fun _ => True) L K u v ↔ calibratedImage c p u v :=
  (quad_links _ _ _ _ _).trans (links_pinhole c p L K hc hp u v)

theorem quadratic_translation (c : E → I) (p : E → J) (L K : E → E → Prop)
    (hc : spansFibre c L) (hp : spansFibre p K) (u v : E → ℝ) :
    quadAtlas (fun U => U = 1) L K u v ↔ restrictedImage (fun U => U = 1) c p u v :=
  (quad_links _ _ _ _ _).trans (links_iff (fun U => U = 1) rfl c p _ _ hc hp u v)

theorem quadratic_roll (c : E → I) (p : E → J) (L K : E → E → Prop)
    (hc : spansFibre c L) (hp : spansFibre p K) (u v : E → ℝ) (n : V3) :
    let fixed := fun U : M3 => U *ᵥ n = n
    quadAtlas fixed L K u v ↔ restrictedImage fixed c p u v :=
  (quad_links _ _ _ _ _).trans (links_iff _ (one_mulVec n) c p _ _ hc hp u v)
end ObsGeom
