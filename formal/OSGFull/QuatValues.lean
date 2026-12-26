import OSGFull.QuatPhysical
open Matrix ObsGeom OSG.Packing OSG.Oblique Set
noncomputable section
namespace OSG.Quat
variable {Y σ d : ℝ} {s : Rig} {p : Pair} {c : Atlas}

def score (n : V3) (s : Rig) (d : ℝ) (u : Vec) (a : Bank) :=
  evaluate n (a,u) / denominator (obs s) d

theorem represented (hd : large Y σ d) (h : Valid (scene s p) Y σ) (hm : matchTag s c d)
    (n : V3) (u : Vec) (hc : chart n c u = s) :
    score n s d u '' choices d p c =
      charts (scene s p) d ∪ charts (Oblique.flip (scene s p)) d := by
  have hh (b k : Bool) (hk : admitted c (b,k)) (z : ℝ × ℝ) :
      score n s d u (inject c (encoded p (b,k) z)) =
        (if k then near else ordinary) (scene (prior s b) (points p b)) z := by
    have hq : 0 < denominator (obs s) d :=
      (positive_denominator h hd).1.trans_le (positive_denominator h hd).2
    rw [score,value,hc,forward hd h hm b k hk z,mul_div_cancel_left₀ _ hq.ne']
  have act (b : Bool) : gate c b = true ↔ active (scene (prior s b) (points p b)) d := by
    rw [gate_eq hm b p];exact (truth _ _).1
  ext r
  constructor
  · rintro ⟨_,⟨⟨b,k⟩,hk,z,hz,rfl⟩,rfl⟩
    rw [hh b k hk]
    cases b <;> cases k
    · exact Or.inl (Or.inl ⟨z,hz,rfl⟩)
    · exact Or.inl (Or.inr ⟨(act false).mp (hk.resolve_left (by simp)),z,hz,rfl⟩)
    · exact Or.inr (Or.inl ⟨z,hz,rfl⟩)
    · exact Or.inr (Or.inr ⟨(act true).mp (hk.resolve_left (by simp)),z,hz,rfl⟩)
  · have aux (b : Bool) (hr : r ∈ charts (scene (prior s b) (points p b)) d) :
        r ∈ score n s d u '' choices d p c := by
      rcases hr with ⟨z,hz,rfl⟩|⟨hg,z,hz,rfl⟩
      · have hk : admitted c (b,false) := Or.inl rfl
        exact ⟨_,⟨(b,false),hk,z,hz,rfl⟩,hh b false hk z⟩
      · have hk : admitted c (b,true) := Or.inr ((act b).mpr hg)
        exact ⟨_,⟨(b,true),hk,z,hz,rfl⟩,hh b true hk z⟩
    exact fun hr => hr.elim (aux false) (aux true)
end OSG.Quat
