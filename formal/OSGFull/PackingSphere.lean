import OSGFull.PackingCells
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Matrix Set
noncomputable section
namespace OSG.Packing
variable {n : ℕ}
abbrev Face (n : ℕ) := Fin (n+1) × Bool
def raw (c : Face n) (z : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) c.1 (if c.2 then 1 else -1) z
def normSq (w : Fin (n+1) → ℝ) := ∑ i, w i ^2
def direction (c : Face n) (z : Fin n → ℝ) (i : Fin (n+1)) :=
  raw c z i / Real.sqrt (normSq (raw c z))

theorem sphere_chart (c : Face n) : ContDiff ℝ 2 (direction c) := by
  have h (i : Fin (n+1)) : ContDiff ℝ 2 (fun z => raw c z i) := by
    by_cases hi : i=c.1
    · subst i; simp only [raw,Fin.insertNth_apply_same];fun_prop
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [raw,Fin.insertNth_apply_succAbove]
    fun_prop
  have pos (z : Fin n → ℝ) : 0 < normSq (raw c z) := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c.1,Finset.mem_univ _,?_⟩
    simp [raw]
  have hd : ContDiff ℝ 2 (fun z => normSq (raw c z)) := by unfold normSq;fun_prop
  exact contDiff_pi.mpr fun i => (h i).div (hd.sqrt fun z => (pos z).ne')
    (fun z => (Real.sqrt_pos.mpr (pos z)).ne')

theorem sphere_cover (w : Fin (n+1) → ℝ) (hw : normSq w = 1) :
    ∃ c : Face n, ∃ z : Fin n → ℝ, (∀ i, |z i| ≤ 1) ∧ direction c z = w := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) Finset.univ_nonempty
  have hp : 0 < |w i| := by
    by_contra! hz
    have h (j) : w j = 0 := abs_nonpos_iff.mp ((hm j (Finset.mem_univ _)).trans hz)
    simp [normSq,h] at hw
  let c : Face n := (i,decide (0 ≤ w i))
  let z := fun j => w (i.succAbove j)/|w i|
  have hr (j : Fin (n+1)) : raw c z j = w j/|w i| := by
    by_cases e : j=i
    · subst j
      simp only [raw,c,Fin.insertNth_apply_same,decide_eq_true_eq]
      rw [eq_div_iff hp.ne']
      split
      · next hh => simp [abs_of_nonneg hh]
      · next hh => simp [abs_of_neg (lt_of_not_ge hh)]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ z k
  have hg : Real.sqrt (normSq (raw c z)) = 1/|w i| := by
    simp only [normSq,hr,div_pow,← Finset.sum_div]
    unfold normSq at hw
    rw [hw,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hp.le]
  refine ⟨c,z,fun j => ?_,?_⟩
  · rw [show z j=w (i.succAbove j)/|w i| from rfl,abs_div,abs_abs,div_le_one hp]
    exact hm _ (Finset.mem_univ _)
  · funext j; rw [direction,hg,hr]; field_simp

abbrev Atlas := Face 2 × Face 3 × Bool × Bool
def atT (c : Atlas) (z : Vec) := direction c.1 (fun i => z (Fin.castAdd 3 i))
def atQ (c : Atlas) (z : Vec) := direction c.2.1 (fun i => z (Fin.natAdd 2 i))

theorem atlas_smooth (c : Atlas) : ContDiff ℝ 2 (atT c) ∧ ContDiff ℝ 2 (atQ c) :=
  ⟨(sphere_chart _).comp (f := fun z : Vec => fun i : Fin 2 => z (Fin.castAdd 3 i)) (by fun_prop),
   (sphere_chart _).comp (f := fun z : Vec => fun i : Fin 3 => z (Fin.natAdd 2 i)) (by fun_prop)⟩

theorem atlas_cover (t : Fin 3 → ℝ) (q : Fin 4 → ℝ)
    (ht : normSq t=1) (hq : normSq q=1) (a b : Bool) :
    Fintype.card Atlas = 192 ∧ ∃ c : Atlas, ∃ z ∈ cube,
      atT c z=t ∧ atQ c z=q ∧ c.2.2=(a,b) := by
  obtain ⟨u,x,hx,hu⟩ := sphere_cover t ht
  obtain ⟨v,y,hy,hv⟩ := sphere_cover q hq
  have h (i : Fin (2+3)) : |Fin.append x y i| ≤ 1 := by
    refine Fin.addCases ?_ ?_ i
    · intro j;rw [Fin.append_left];exact hx j
    · intro j;rw [Fin.append_right];exact hy j
  refine ⟨by simp [Atlas,Face],(u,v,a,b),Fin.append x y,?_,?_,?_,rfl⟩
  · exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  · simpa only [atT,Fin.append_left] using hu
  · simpa only [atQ,Fin.append_right] using hv
end OSG.Packing
