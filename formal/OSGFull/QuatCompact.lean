import OSGFull.QuatSmooth
import OSGFull.ObliqueMajor
open Matrix ObsGeom OSG.Packing OSG.Oblique Set Metric
noncomputable section
namespace OSG.Quat

def box (d : ℝ) (m : Mode) := if m.2 then smallBox d else mainBox d
def admitted (c : Atlas) (m : Mode) := m.2 = false ∨ gate c m.1 = true
def choices (d : ℝ) (p : Pair) (c : Atlas) : Set Bank :=
  {u | ∃ m, admitted c m ∧ ∃ z ∈ box d m, inject c (encoded p m z) = u}

def ambient (Y d : ℝ) : Set Bank :=
  ⋃ c : Atlas, ⋃ m : Mode, (fun w : Pair × ℝ × ℝ => inject c (encoded w.1 m w.2)) ''
    (closedBall (0:Pair) (1+Y) ×ˢ box d m)

theorem box_compact (d : ℝ) (m : Mode) : IsCompact (box d m) := by
  unfold box
  split <;> exact isCompact_Icc.prod isCompact_Icc

theorem forms_cont (m : Mode) (w : Pair × ℝ × ℝ) (h : m.2=false → 0 < w.2.1)
    (j : Fin 3) (i : I) :
    ContinuousAt (fun z : Pair × ℝ × ℝ => forms m.2 (points z.1 m.1) z.2 j i) w := by
  cases i with
  | inl i =>
    cases e : m.2
    · have hn := h e
      fin_cases j <;> fin_cases i <;> simp [forms,coeff] <;> fun_prop (disch := exact hn.ne')
    · fin_cases j <;> fin_cases i <;> simp [forms,coeff] <;> fun_prop
  | inr i =>
    obtain ⟨a,b⟩ := i
    cases e : m.2 <;> fin_cases j <;> fin_cases a <;> simp [forms,coeff] <;>
      cases em : m.1 <;> (try simp [points,Prod.swap]) <;> fun_prop

variable {Y σ d : ℝ}
theorem coef_cont (hd : large Y σ d) (m : Mode) (c : Atlas)
    (w : Pair × ℝ × ℝ) (hw : w.2 ∈ box d m) :
    ContinuousAt (fun z : Pair × ℝ × ℝ => inject c (encoded z.1 m z.2)) w := by
  have h : m.2=false → 0 < w.2.1 := by
    intro e; simp only [box,e,Bool.false_eq_true,if_false] at hw
    exact hd.size.1.trans_le hw.1.1
  have hh := forms_cont m w h
  apply continuousAt_pi.mpr
  intro t
  by_cases ht : t=c
  · simp only [inject,ht,if_true]
    apply continuousAt_pi.mpr
    intro i
    simp only [encoded]
    split
    · refine ((ContinuousAt.mul (hh 0 _) (hh 0 _)).add ((hh 1 _).mul (hh 1 _))).add
        (((hh 2 _).mul (hh 2 _)).div (by fun_prop) (by positivity))
    · exact continuousAt_const
  · simp only [inject,if_neg ht];exact continuousAt_const

theorem ambient_compact (hd : large Y σ d) : IsCompact (ambient Y d) :=
  isCompact_iUnion fun c => isCompact_iUnion fun m =>
    ((isCompact_closedBall _ _).prod (box_compact d m)).image_of_continuousOn
      (fun w hw => (coef_cont hd m c w hw.2).continuousWithinAt)

theorem choices_compact (hd : large Y σ d) (p : Pair) (c : Atlas) :
    (choices d p c).Nonempty ∧ IsCompact (choices d p c) := by
  refine ⟨⟨_,(false,false),Or.inl rfl,(1,0),hd.face,rfl⟩,?_⟩
  let V := fun m : Mode => (fun z => inject c (encoded p m z)) '' box d m
  have he : choices d p c = ⋃ m : {m // admitted c m}, V m.val := by
    ext u
    constructor
    · rintro ⟨m,hm,z,hz,rfl⟩; exact mem_iUnion.mpr ⟨⟨m,hm⟩,z,hz,rfl⟩
    · intro h
      obtain ⟨⟨m,hm⟩,z,hz,rfl⟩ := mem_iUnion.mp h
      exact ⟨m,hm,z,hz,rfl⟩
  rw [he]
  apply isCompact_iUnion
  intro m
  exact (box_compact d _).image_of_continuousOn fun z hz =>
    ((coef_cont hd _ c (p,z) hz).comp (f := fun q => (p,q)) (by fun_prop)).continuousWithinAt

theorem bounded (u : V3) : ‖u‖ ≤ Chord.len u := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) (sq_pos' u)).mpr
  rw [sq_abs,pow_two]
  exact Finset.single_le_sum (f := fun j => u j*u j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem included (n t : V3) (R : M3) (hr : Proper R) (p : Pair) (c : Atlas)
    (h : Valid (scene (rig n t R) p) Y σ) : choices d p c ⊆ ambient Y d := by
  have hp : p ∈ closedBall (0:Pair) (1+Y) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    apply max_le
    · apply (bounded _).trans
      simpa only [scene,rig,one_mulVec] using ray_size h
    · apply (bounded _).trans
      simpa only [scene,rig,Oblique.flip,Chord.len,proper_dot hr] using ray_size h.swap
  rintro _ ⟨m,_,z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨m,(p,z),⟨hp,hz⟩,rfl⟩⟩
end OSG.Quat
