import OSGFull.OrderManyUniform
open Matrix ObsGeom Finset OSG.Many MvPolynomial
open OSG.Harmonics (Pose Fn RIdx space roFeat firstR kr harmonic pair rot)
noncomputable section
namespace OSG.OrderMany

abbrev Entry := Fin 3 × Fin 3
abbrev Poly := MvPolynomial Entry ℝ
def entries (R : M3) : Entry → ℝ := fun x => R x.1 x.2

def tensor_poly (i j a b : Fin 3) : Poly :=
  (X (i,a)*X (j,b) + X (i,b)*X (j,a))*C (1/2:ℝ) - C (kr i j * kr a b / 3)

def feature : RIdx → Poly :=
  Sum.elim (fun _ => C 1) (Sum.elim X
    (fun p => tensor_poly (pair p.1).1 (pair p.1).2 (pair p.2).1 (pair p.2).2))

theorem feature_count : Fintype.card RIdx = 35 := by
  simp [RIdx,Harmonics.I,Harmonics.D]

theorem tensor_degree (i j a b : Fin 3) : (tensor_poly i j a b).totalDegree ≤ 2 := by
  unfold tensor_poly
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

theorem feature_degree (s : RIdx) : (feature s).totalDegree ≤ 2 := by
  rcases s with e | s | p
  · change (C (σ := Entry) (1:ℝ)).totalDegree ≤ 2
    simp
  · change (X s : Poly).totalDegree ≤ 2
    simp
  · exact tensor_degree _ _ _ _

theorem tensor_eval (i j a b : Fin 3) (z : Pose) :
    eval (entries z.R) (tensor_poly i j a b) = harmonic i j a b z := by
  simp [tensor_poly,entries,harmonic]
  ring

theorem feature_eval (s : RIdx) (z : Pose) :
    eval (entries z.R) (feature s) = roFeat s z := by
  rcases s with e | s | p
  · exact eval_C _
  · exact eval_X _
  · exact tensor_eval _ _ _ _ z

def combination (c : RIdx → ℝ) : Poly := ∑ s, C (c s)*feature s

theorem combination_degree (c : RIdx → ℝ) : (combination c).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro s _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact feature_degree s

theorem A2.representation {f : Fn} (h : A2 f) :
    ∃ c : RIdx → ℝ, ∀ z,
      f z = ∑ s, c s * roFeat s z ∧
      f z = eval (entries z.R) (combination c) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show f ∈ space roFeat from h)
  refine ⟨c,fun z => ?_⟩
  rw [← hc]
  simp [combination,Finset.sum_apply,feature_eval]

theorem A1.representation {f : Fn} (h : A1 f) :
    ∃ P : Poly, P.totalDegree ≤ 1 ∧ ∀ z, f z = eval (entries z.R) P := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show f ∈ space firstR from h)
  let vars : Option Entry → Poly := fun i => i.elim (C 1) X
  refine ⟨∑ i, C (c i)*vars i,?_,fun z => ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    cases i <;> simp [vars]
  · rw [← hc,Finset.sum_apply,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,eval_C,Pi.smul_apply,smul_eq_mul]
    congr 1
    cases i <;> simp [vars,firstR,rot,entries]

end OSG.OrderMany
