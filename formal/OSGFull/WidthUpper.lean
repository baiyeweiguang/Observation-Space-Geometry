import OSGFull.WidthCodec
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n d : ℕ}

/-- Admissible uniform error budgets for a continuous encoder on the open
measurement cube, with no regularity requirement on the decoder. -/
def budgets (n d : ℕ) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ enc : Knots n → Knots d, ContinuousOn enc {x | admissible x} ∧
    ∃ dec : Knots d → ℝ → ℝ, ∀ x, admissible x → ∀ s ∈ Set.Icc (0:ℝ) 1,
      |average x s - dec (enc x) s| ≤ e}

def width (n d : ℕ) := sInf (budgets n d)

theorem budgets_bdd (n d : ℕ) : BddBelow (budgets n d) :=
  ⟨0,fun _ he => he.1⟩

theorem construct (hn : 0 < n) (hd : 2 ≤ d) :
    upper ((d+1)/3) ∈ budgets n d := by
  let K := (d+1)/3
  have hk : 0 < K := (slots hd).1
  obtain ⟨e⟩ : Nonempty (Slot K ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (slots hd).2
  refine ⟨by unfold upper;positivity,pack e ∘ record K ∘ sorted,
    ((pack_cont e).comp ((record_cont K).comp sort_cont)).continuousOn,
    fun z => unpack (z ∘ e),fun x hx s _ => ?_⟩
  have hs : admissible (sorted x) := fun i => hx (Tuple.sort x i)
  simp only [Function.comp_apply,pack_read,unpack_read hn hk _ hs]
  have he := approximation (x := sorted x) (Tuple.monotone_sort x) hs hk s
  rw [show average (sorted x) s = average x s from congrArg (fun r : ℝ => r/n) (sort_profile x s)] at he
  exact he

theorem upper_bound (hn : 0 < n) (hd : 2 ≤ d) :
    width n d ≤ 32 / (27 * ((((d+1)/3 : ℕ) : ℝ))^3) :=
  csInf_le (budgets_bdd n d) (construct hn hd)

theorem store_all (h : n ≤ d) : 0 ∈ budgets n d := by
  let e : Fin n ↪ Fin d := Fin.castLEEmb h
  let enc := fun x : Knots n => fun j : Fin d => ∑ i, if e i=j then x i else 0
  have hc : Continuous enc := by
    apply continuous_pi
    intro j
    unfold enc
    apply continuous_finset_sum
    intro i _
    by_cases hi : e i=j
    · simp only [if_pos hi];exact continuous_apply i
    · simp only [if_neg hi];exact continuous_const
  refine ⟨le_rfl,enc,hc.continuousOn,fun z => average (z ∘ e),fun x _ s _ => ?_⟩
  have he : enc x ∘ e = x := by funext i;simp [enc,e.injective.eq_iff]
  dsimp only
  rw [he,sub_self,abs_zero]

theorem exact_width (h : n ≤ d) : width n d = 0 :=
  le_antisymm (csInf_le (budgets_bdd n d) (store_all h))
    (le_csInf ⟨_,store_all h⟩ (fun _ he => he.1))

theorem uniform_upper {K : ℕ} (hk : 0 < K) (hn : 0 < n) :
    width n (3*K-1) ≤ 32/(27*(K:ℝ)^3) := by
  have he := upper_bound hn (show 2 ≤ 3*K-1 by omega)
  rw [show (3*K-1+1)/3=K by omega] at he
  exact he

end OSG.Width
