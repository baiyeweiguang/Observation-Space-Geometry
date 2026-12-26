import ObsGeom.Cone
open ObsGeom
noncomputable section
namespace OSG.Parallel

abbrev Data (K P : Type) := K → P → Fin 2 → ℝ
abbrev Offset (P : Type) := P → Fin 2 → ℝ
abbrev Baseline (K : Type) [Fintype K] := EuclideanSpace ℝ (K × Fin 2)

variable {K P : Type} [Fintype K]

def mean (y : Data K P) (j : P) (k : Fin 2) :=
  (∑ i, y i j k) / (Fintype.card K : ℝ)

def tracks (y : Data K P) (j : P) : Baseline K :=
  WithLp.toLp 2 (fun p : K × Fin 2 => y p.1 j p.2 - mean y j p.2)

def Centered (b : Baseline K) := ∀ k, ∑ i, b (i,k) = 0

theorem mean_zero [Nonempty K] (f : K → ℝ) :
    ∑ i, (f i - (∑ l, f l) / (Fintype.card K : ℝ)) = 0 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hn,sub_self]

theorem tracks_centered [Nonempty K] (y : Data K P) (j : P) :
    Centered (tracks y j) :=
  fun k => mean_zero (fun i => y i j k)

theorem scalar_split (f : K → ℝ) (hf : ∑ i, f i = 0) (c : ℝ) :
    (∑ i, (f i + c)^2) = (∑ i, (f i)^2) + (Fintype.card K : ℝ) * c^2 := by
  simp_rw [add_sq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hf,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem channel_split [Nonempty K] (y : Data K P) (a : Offset P) {b : Baseline K}
    (hb : Centered b) (r : P → ℝ) (j : P) (k : Fin 2) :
    (∑ i, (y i j k - (a j k + b (i,k) * r j))^2) =
      (∑ i, ((tracks y j - r j • b) (i,k))^2) +
      (Fintype.card K : ℝ) * (mean y j k - a j k)^2 := by
  let f := fun i => (tracks y j - r j • b) (i,k)
  have hf : ∑ i, f i = 0 := by
    simp only [f,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,(tracks_centered y j) k,hb k,mul_zero,sub_zero]
  have he (i : K) : y i j k - (a j k + b (i,k) * r j) = f i + (mean y j k - a j k) := by
    simp only [f,tracks,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  exact scalar_split f hf _

variable [Fintype P]

def cost (y : Data K P) (a : Offset P) (b : Baseline K) (r : P → ℝ) :=
  ∑ j, ∑ i, ∑ k, (y i j k - (a j k + b (i,k) * r j))^2

def offsetError (y : Data K P) (a : Offset P) :=
  ∑ j, ∑ k, (Fintype.card K : ℝ) * (mean y j k - a j k)^2

theorem aggregate_centered [Nonempty K] (y : Data K P) (r : P → ℝ) :
    Centered (aggregate (tracks y) r) := by
  intro k
  have he (i : K) : aggregate (tracks y) r (i,k) = ∑ j, r j * tracks y j (i,k) := by
    change EuclideanSpace.proj (i,k) (aggregate (tracks y) r) = _
    rw [aggregate,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  simp only [he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,fun j => tracks_centered y j k,mul_zero,Finset.sum_const_zero]

theorem cost_split [Nonempty K] (y : Data K P) (a : Offset P)
    {b : Baseline K} (hb : Centered b) (r : P → ℝ) :
    cost y a b r = trackError (tracks y) r b + offsetError y a := by
  unfold cost trackError offsetError
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,euclidean_square,Fintype.sum_prod_type,
    Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset (Fin 2)))]
  simp_rw [channel_split y a hb r j]
  rw [Finset.sum_add_distrib]

theorem cost_at_mean [Nonempty K] (y : Data K P) {b : Baseline K}
    (hb : Centered b) (r : P → ℝ) :
    cost y (mean y) b r = trackError (tracks y) r b := by
  rw [cost_split y (mean y) hb]
  simp [offsetError]

theorem cost_floor [Nonempty K] (y : Data K P) (a : Offset P) {b : Baseline K}
    (hb : Centered b) (r : P → ℝ) :
    trackError (tracks y) r b ≤ cost y a b r := by
  rw [cost_split y a hb]
  exact le_add_of_nonneg_right (by unfold offsetError; positivity)

theorem track_floor (y : Data K P) {r : P → ℝ} (hr : positiveUnit r) (b : Baseline K) :
    trackError (tracks y) r (aggregate (tracks y) r) ≤ trackError (tracks y) r b := by
  rw [track_split _ _ _ hr.2,track_split _ _ _ hr.2,sub_self,norm_zero]
  simp

def Attained (y : Data K P) :=
  ∃ (a : Offset P) (b : Baseline K) (r : P → ℝ), Centered b ∧ positiveUnit r ∧
    ∀ a' b' r', Centered b' → positiveUnit r' → cost y a b r ≤ cost y a' b' r'

theorem centered_iff [Nonempty K] (y : Data K P) :
    Attained y ↔ ∃ r b, positiveUnit r ∧
      ∀ q, positiveUnit q → ∀ c, trackError (tracks y) r b ≤ trackError (tracks y) q c := by
  constructor
  · rintro ⟨a,b,r,hb,hr,h⟩
    refine ⟨r,b,hr,fun q hq c => ?_⟩
    have he := h (mean y) _ q (aggregate_centered y q) hq
    rw [cost_at_mean y (aggregate_centered y q)] at he
    exact (cost_floor y a hb r).trans (he.trans (track_floor y hq c))
  · rintro ⟨r,b,hr,h⟩
    refine ⟨mean y,_,r,aggregate_centered y r,hr,fun a' b' r' hb' hr' => ?_⟩
    rw [cost_at_mean y (aggregate_centered y r)]
    exact (track_floor y hr b).trans ((h r' hr' b').trans (cost_floor y a' hb' r'))

theorem spectral [Nonempty K] (y : Data K P) :
    Attained y ↔ ∃ r : EuclideanSpace ℝ P,
      positiveUnit r.ofLp ∧ topDirection (tracksMap (tracks y)) r :=
  (centered_iff y).trans (track_exists_spectral (tracks y))

end OSG.Parallel
