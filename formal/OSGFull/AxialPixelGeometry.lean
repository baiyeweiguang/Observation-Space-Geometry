import OSGFull.AxialPixelView
open Set Matrix ObsGeom
noncomputable section
namespace OSG.Axial
variable {p : ℕ}

theorem centers_injective (s : Fin p → ℝ) (hi : Function.Injective s) (t : ℝ)
    (ht : t ∈ window) : Function.Injective (center s t) := by
  have hn : t ≠ 0 := by linarith [ht.1]
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (hn (congrFun h 2))
  · exact False.elim (hn (congrFun h.symm 2))
  · exact congrArg some (hi (congrFun h 0))

theorem transverse (s : Fin p → ℝ) (hi : Function.Injective s) (t : ℝ)
    (ht : t ∈ window) (i j : Fin p) (hij : i ≠ j) :
    crossProduct (center s t (some j)-center s t (some i))
      (center s t none-center s t (some i)) ≠ 0 := by
  have hn : t ≠ 0 := by linarith [ht.1]
  have hdiff : s j - s i ≠ 0 := sub_ne_zero.mpr (hi.ne hij.symm)
  intro h
  have he := congrFun h 1
  simp [cross_apply,center,hdiff,hn] at he

theorem motion (s : Fin p → ℝ) (t u : ℝ) :
    (∀ i, center s t (some i) = center s u (some i)) ∧
    center s t none - center s u none = ![0,0,t-u] := by
  refine ⟨fun _ => rfl,?_⟩
  funext i;fin_cases i <;> simp [center]

theorem number_of_views (p : ℕ) : Fintype.card (Option (Fin p)) = p+1 := by simp

end OSG.Axial
