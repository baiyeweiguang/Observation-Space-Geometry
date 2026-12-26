import OSGFull.DepthTreeCoord
import OSGFull.DepthTreeFunctor
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

variable {I J E L K B : Type} [CommRing B] [Algebra ℝ B]
variable {N : Network I J E L K} {p : Pack I J E B}

theorem local_value (h : Consistent N p) (g : base I J →ₐ[ℝ] B)
    (hg : ∀ a, g (var a)=tuple p.R p.C p.X a) (e : E) (k : Fin 3) :
    g (localCoord N e k) = p.s e * bearing (p.u e) k := by
  rw [localCoord,coordinates,map_sum]
  simp only [map_mul,map_sub,hg,tuple]
  exact congrFun (h.2 e).2 k

theorem lift_base [Fintype E] (h : Consistent N p) (g : base I J →ₐ[ℝ] B)
    (hg : ∀ a, g (var a)=tuple p.R p.C p.X a) :
    ∃ f : LocalRing N →ₐ[ℝ] B, ∀ b, f (includeBase N b) = g b := by
  have hu : IsUnit (g (denom (localCoord N))) := by
    rw [denom,map_prod,IsUnit.prod_iff]
    intro e _
    rw [local_value h g hg]
    change IsUnit (p.s e*1)
    rw [mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨_,(h.2 e).1⟩
  obtain ⟨f,hf⟩ := DepthRing.lift (localCoord N) g.toRingHom hu
  have hc (c : ℝ) : f (algebraMap ℝ (LocalRing N) c) = algebraMap ℝ B c :=
    (hf (algebraMap ℝ (base I J) c)).trans (g.commutes c)
  exact ⟨{f with commutes' := hc},hf⟩

omit [CommRing B] [Algebra ℝ B] in
theorem pack_ext {p q : Pack I J E B} (hr : ∀ i r c, p.R i r c = q.R i r c)
    (hc : ∀ i r, p.C i r = q.C i r) (hx : ∀ j r, p.X j r = q.X j r)
    (hs : ∀ e, p.s e = q.s e) (hi : ∀ e, p.r e = q.r e)
    (hu : ∀ e i, p.u e i = q.u e i) : p=q := by
  cases p
  cases q
  congr
  · exact funext fun i => Matrix.ext (hr i)
  · exact funext fun i => funext (hc i)
  · exact funext fun j => funext (hx j)
  · exact funext hs
  · exact funext hi
  · exact funext fun e => funext (hu e)

/-- Lift a pose over an arbitrary real algebra, including the original
inverse-depth variable and both pixel coordinates at every observation. -/
theorem generic_lift [Fintype E] (h : Consistent N p) :
    ∃ f : LocalRing N →ₐ[ℝ] B, (generic N).map f=p := by
  obtain ⟨g,hg⟩ := extension p.R p.C p.X (fun i => (h.1 i).1) (fun i => (h.1 i).2)
  obtain ⟨f,hf⟩ := lift_base h g hg
  have hs (e) : f ((generic N).s e) = p.s e := by
    change f (gen (localCoord N) (e,none)) = _
    rw [depth]
    change f (includeBase N _) = _
    rw [hf,local_value h g hg]
    exact mul_one _
  refine ⟨f,pack_ext (fun i r c => (hf _).trans (hg (.rot i r c)))
    (fun i r => (hf _).trans (hg (.cam i r)))
    (fun j r => (hf _).trans (hg (.obj j r))) hs ?_ ?_⟩
  · intro e
    have hunit : IsUnit (p.s e) := isUnit_iff_exists_inv.mpr ⟨_,(h.2 e).1⟩
    apply hunit.mul_right_inj.mp
    change p.s e * f ((generic N).r e) = _
    rw [(h.2 e).1,← hs,← map_mul,((generic_ok N).2 e).1,map_one]
  · intro e i
    have hunit : IsUnit (p.s e) := isUnit_iff_exists_inv.mpr ⟨_,(h.2 e).1⟩
    apply hunit.mul_right_inj.mp
    change p.s e * f (gen (localCoord N) (e,some (some i))) = _
    rw [← hs]
    change f (gen (localCoord N) (e,none)) * _ = f ((generic N).s e) * _
    rw [hs,← map_mul,depth,pinhole,num]
    change f (includeBase N _) = _
    rw [hf,local_value h g hg]
    fin_cases i <;> rfl

end OSG.DepthTree
