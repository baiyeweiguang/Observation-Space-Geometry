import OSGFull.CloudStress
import OSGFull.CloudLift
open Matrix ObsGeom
noncomputable section
namespace OSG.Cloud
variable {T I : Type} [Fintype T]

structure Scene where
  a : Cam
  b : Cam
  p : V3
  q : V3

def visible (g : Scene) := 0 < atCam g.a g.p 2 ∧ 0 < atCam g.b g.q 2
def disp (B : ℝ) (g : Scene) := x B g.a g.b g.p g.q
def change (B : ℝ) (g : Scene) := v B (atCam g.a g.p) (atCam g.b g.q)
def normal (B : ℝ) (g : Scene) (f : V3) := (J B g.a g.p)⁻¹ᵀ *ᵥ f
def term (B : ℝ) (g : Scene) (f : V3) :=
  rational B (atCam g.a g.p) (atCam g.b g.q) (normal B g f)

def centered (P : Mat T) (d : V3) : Mat T := Matrix.of fun t => P t - d
def along (u : I → V3) (l : T → I) : Mat T := Matrix.of fun t => u (l t)

omit [Fintype T] in
theorem transformed (B : ℝ) (g : I → Scene) (l : T → I) (a b : Cam)
    (P Y : Mat T) (d : V3) (hb : 0 < B) (hv : ∀ i, visible (g i))
    (h : ∀ t, g (l t) = ⟨a,b,P t,Y t⟩) :
    centered P d + along (fun i => disp B (g i)) l =
      Y * (a.Rᵀ*b.R)ᵀ + ones T * row (a.C - (a.Rᵀ*b.R) *ᵥ b.C - d) := by
  ext t j
  have ht := hv (l t)
  rw [h] at ht
  have hk := backproject B a b (P t) (Y t) hb ht.1 ht.2
  have hm : (Y * (a.Rᵀ*b.R)ᵀ) t j = ((a.Rᵀ*b.R) *ᵥ Y t) j := by
    change (Y t ᵥ* (a.Rᵀ*b.R)ᵀ) j = _
    rw [vecMul_transpose]
  rw [Matrix.add_apply,Matrix.add_apply,hm]
  have hc := congrFun hk j
  simp only [Pi.add_apply,Pi.sub_apply] at hc
  simp [centered,along,disp,h,ones,row,Matrix.mul_apply]
  linarith

structure Edge (T I : Type) [Fintype T] (g : I → Scene) where
  l : T → I
  r : T → I
  a : Cam
  b : Cam
  a' : Cam
  b' : Cam
  P : Mat T
  Y : Mat T
  d : V3
  S : Mat T
  left : ∀ t, g (l t) = ⟨a,b,P t,Y t⟩
  right : ∀ t, g (r t) = ⟨a',b',P t,Y t⟩
  center : equilibrated (centered P d) S
  rank : (centered P d).rank = 3

variable {g : I → Scene}
def stress (e : Edge T I g) := L (centered e.P e.d) e.S
def traceGap (e : Edge T I g) (u : I → V3) :=
  ((along u e.l)ᵀ * stress e * along u e.l - (along u e.r)ᵀ * stress e * along u e.r).trace

theorem congruent (B : ℝ) (hb : 0 < B) (hv : ∀ i, visible (g i)) (e : Edge T I g) :
    let u := fun i => disp B (g i)
    traceGap e u = 2 * ∑ t, e.S t ⬝ᵥ (u (e.r t) - u (e.l t)) := by
  intro u
  let D := centered e.P e.d
  obtain ⟨ha,_,hc,hp⟩ := representation D e.S e.rank e.center
  change (stress e)ᵀ = stress e at ha
  change stress e * ones T = 0 at hc
  change stress e * D = e.S at hp
  have he : Q (stress e) (D + along u e.l) = Q (stress e) (D + along u e.r) := by
    unfold D u
    rw [transformed _ _ _ _ _ _ _ _ hb hv e.left,transformed _ _ _ _ _ _ _ _ hb hv e.right,
        rigid _ _ _ _ ha hc (proper_change _ _),rigid _ _ _ _ ha hc (proper_change _ _)]
  rw [expand _ _ _ _ ha hp,expand _ _ _ _ ha hp] at he
  rw [traceGap,trace_sub]
  simp only [dotProduct_sub,Finset.sum_sub_distrib]
  have he' (l : T → I) (t : T) : along u l t = u (l t) := rfl
  simp only [Q,he'] at he
  linarith

variable [Fintype I] [DecidableEq I]
def nodal (e : Edge T I g) (i : I) :=
  ∑ t, ((if e.r t = i then e.S t else (0:V3)) - (if e.l t = i then e.S t else (0:V3)))

theorem weak_form (e : Edge T I g) (u : I → V3) :
    ∑ i, nodal e i ⬝ᵥ u i = ∑ t, e.S t ⬝ᵥ (u (e.r t) - u (e.l t)) := by
  simp only [nodal,sum_dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have ite_dotProduct (a b : I) (p q : V3) : (if a = b then p else 0) ⬝ᵥ q = if a=b then p ⬝ᵥ q else 0 := by
    by_cases h : a=b <;> simp [h]
  simp [sub_dotProduct,Finset.sum_sub_distrib,ite_dotProduct,dotProduct_sub]
end OSG.Cloud
