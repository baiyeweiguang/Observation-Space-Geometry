import OSGFull.VisibleArc
noncomputable section
open OSG.Four OSG.LocalFamily Matrix Set Filter ObsGeom
open scoped ContDiff Topology
namespace OSG.Visible
variable {J : Type} [Finite J]
def lerp (x y : V3) (t : ℝ) := (1-t) • x + t • y

theorem camera (W : M3) (u v : V3) (x y : J → V3) (hw : Proper W)
    (hx : ∀ j, 0 < (W *ᵥ x j + u) 2) (hy : ∀ j, 0 < (y j + v) 2) :
    ∃ (f : ℝ → Fin 3 → V3) (a : ℝ → V3),
      Matrix.of (f 0) = W ∧ Matrix.of (f 1) = 1 ∧ a 0 = u ∧ a 1 = v ∧
      ∀ t ∈ Icc (0:ℝ) 1, Proper (Matrix.of (f t)) ∧ ContDiffAt ℝ ω f t ∧
        ContDiffAt ℝ ω a t ∧ ∀ j, 0 < (Matrix.of (f t) *ᵥ lerp (x j) (y j) t + a t) 2 := by
  obtain ⟨f,hf,hf',hr⟩ := path hw
  let z := fun j t => (Matrix.of (f t) *ᵥ lerp (x j) (y j) t + lerp u v t) 2
  have hd (j : J) : ContinuousOn (z j) (Icc (0:ℝ) 1) := by
    intro t ht
    have h := (hr t ht).2.continuousAt
    have c (i k) := continuousAt_pi.mp (continuousAt_pi.mp h i) k
    apply ContinuousAt.continuousWithinAt
    simp only [z,lerp,mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.of_apply]
    fun_prop
  have he (j) : 0 < z j 0 := by simpa [z,hf,lerp] using hx j
  have he' (j) : 0 < z j 1 := by simpa [z,hf',lerp] using hy j
  choose c hc using fun j => raise_depth (z j) (hd j) (he j) (he' j)
  obtain ⟨d,hd'⟩ := (Set.finite_range c).bddAbove
  let a := fun t : ℝ => lerp u v t + (d*(t*(1-t))) • (![0,0,1] : V3)
  refine ⟨f,a,hf,hf',by ext i; fin_cases i <;> simp [a,lerp] <;> rfl,by ext i; fin_cases i <;> simp [a,lerp] <;> rfl,fun t ht =>
    ⟨(hr t ht).1,(hr t ht).2,?_,?_⟩⟩
  · unfold a lerp
    fun_prop
  · intro j
    have hp := hc j d (hd' ⟨j,rfl⟩) t ht
    simpa [a,z,add_assoc] using hp

variable {A B : Type} [Fintype A] [Fintype B]

def Good (s : Model A B) := fixed s ∧ calibrated s ∧ valid (samples s) ∧ P s (.inl 0) 2 = 1

omit [Fintype A] [Fintype B] in
theorem destination : Good (clone (A := A) (B := B) witness) := by
  obtain ⟨hf,hc,hp,he⟩ := visible_witness
  exact ⟨hf,fun i => hc (foldId i),fun e => hp (foldId e.1,foldId e.2),he⟩

omit [Fintype A] in
theorem lift_camera {s : Model A B} (hs : Good s) (i : Camera A) :
    let w : Model A B := clone witness
    ∃ (f : ℝ → Fin 3 → V3) (a : ℝ → V3),
      Matrix.of (f 0) = R s i ∧ Matrix.of (f 1) = R w i ∧ a 0 = T s i ∧ a 1 = T w i ∧
      ∀ t ∈ Icc (0:ℝ) 1, Proper (Matrix.of (f t)) ∧ ContDiffAt ℝ ω f t ∧
        ContDiffAt ℝ ω a t ∧ (∀ j, 0 < (Matrix.of (f t) *ᵥ lerp (P s j) (P w j) t + a t) 2) ∧
        (i = .inl 0 → Matrix.of (f t) = 1 ∧ a t = 0) := by
  classical
  let w : Model A B := clone witness
  have hg : Good w := destination
  have hw (l : Camera A) : R w l = 1 := rfl
  have hy (j : Point B) : 0 < (P w j + T w i) 2 := by
    have hp := hg.2.2.1 (i,j)
    simpa only [samples,hw,one_mulVec] using hp
  by_cases hn : i = .inl 0
  · subst i
    refine ⟨fun _ i j => (1 : M3) i j,fun _ => 0,hs.1.1.symm,rfl,hs.1.2.symm,
      hg.1.2.symm,fun t ht => ⟨by change Proper 1; simp [Proper],contDiffAt_const,
        contDiffAt_const,?_,fun _ => ⟨rfl,rfl⟩⟩⟩
    intro j
    have hz : 0 < P s j 2 := by
      simpa only [samples,hs.1.1,hs.1.2,one_mulVec,add_zero] using hs.2.2.1 (.inl 0,j)
    have hz' : 0 < P w j 2 := by simpa only [hg.1.2,add_zero] using hy j
    change 0 < ((1:M3) *ᵥ lerp (P s j) (P w j) t + 0) 2
    rw [one_mulVec,add_zero]
    change 0 < (1-t)*P s j 2 + t*P w j 2
    rcases ht.1.eq_or_lt with e|e
    · rw [← e];simpa using hz
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz.le) (mul_pos e hz')
  obtain ⟨f,a,e,g,b,c,d⟩ := camera (R s i) (T s i) (T w i) (P s) (P w) (hs.2.1 i)
    (fun j => hs.2.2.1 (i,j)) hy
  exact ⟨f,a,e,g,b,c,fun t ht => ⟨(d t ht).1,(d t ht).2.1,(d t ht).2.2.1,
    (d t ht).2.2.2,fun h => (hn h).elim⟩⟩

end OSG.Visible
