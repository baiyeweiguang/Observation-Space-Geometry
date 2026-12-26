import OSGFull.LocalTiles
open Module OSG.Four
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type}
abbrev Edge (A B : Type) := Camera A × Point B
def edgeOf (r : Row A B) (u : Index) : Edge A B :=
  (cameraLabel r.1 r.2 u.1,pointLabel r.1 r.2 u.2)
def seed : Row A B := ⟨.inl (),⟨0,by simp [width]⟩⟩
def root : Edge A B := (.inl 0,.inl 0)

theorem cover (e : Edge A B) : ∃ r : Row A B, ∃ u, edgeOf r u = e := by
  rcases e with ⟨a|a,b|b⟩
  · exact ⟨seed,(a,b),rfl⟩
  · exact ⟨⟨.inr (.inr (.inl b)),⟨0,by simp [width]⟩⟩,(a,3),rfl⟩
  · exact ⟨⟨.inr (.inl a),⟨0,by simp [width]⟩⟩,(2,b),rfl⟩
  · exact ⟨⟨.inr (.inr (.inr (a,b))),⟨0,by simp [width]⟩⟩,(2,3),rfl⟩

theorem overlap (r : Row A B) : ∃ u, edgeOf r (0,0) = edgeOf seed u := by
  rcases r with ⟨_ | a | b | ⟨a,b⟩,i⟩
  · exact ⟨(0,0),rfl⟩
  · exact ⟨(0,0),rfl⟩
  · exact ⟨(0,0),rfl⟩
  · exact ⟨(1,0),rfl⟩

theorem propagation (v : Edge A B → ℝ)
    (h : ∀ r : Row A B, ∀ u, v (edgeOf r u) = v (edgeOf r (0,0)))
    (hf : v root = 0) : v = 0 := by
  funext e
  obtain ⟨r,u,rfl⟩ := cover e
  obtain ⟨j,hj⟩ := overlap r
  rw [h,hj,h seed j]
  exact hf

def crop (r : Row A B) : (Edge A B → ℝ) →L[ℝ] Depth :=
  ContinuousLinearMap.pi fun u => ContinuousLinearMap.proj (edgeOf r u)

def cropAll (z : Edge A B → ℝ) := fun r : Row A B => crop r z

theorem depth_constant {x : Pixel} {z v : Depth}
    (h : regular (x,z)) (hc : compatible (x,z))
    (hr : finrank ℝ (LinearMap.range
      (OSG.Border.restricted (fderiv ℝ F (x,z))).toLinearMap) = 11)
    (hv : fderiv ℝ F (x,z) (0,v) = 0) : ∀ u, v u = v (0,0) := by
  let D := (OSG.Border.restricted (fderiv ℝ F (x,z))).toLinearMap
  let e : Depth := fun _ => 1
  have he : D e = 0 :=
    OSG.Border.vertical scaling ((lift _ h).mpr hc) (f_smooth.differentiable (by simp) _).hasFDerivAt
  have hn : e ≠ 0 := fun h0 => one_ne_zero (congrFun h0 (0,0))
  have hk : Submodule.span ℝ {e} = LinearMap.ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
    rw [finrank_span_singleton hn]
    have hf := D.finrank_range_add_finrank_ker
    rw [show finrank ℝ Depth = 12 by simp [Depth,Index]] at hf
    change finrank ℝ (LinearMap.range D) = 11 at hr
    omega
  have hh : v ∈ LinearMap.ker D := hv
  rw [← hk] at hh
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hh
  exact fun _ => rfl
end OSG.LocalFamily
