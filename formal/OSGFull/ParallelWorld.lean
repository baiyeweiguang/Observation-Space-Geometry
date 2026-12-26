import OSGFull.ParallelCenter
open ObsGeom
noncomputable section
namespace OSG.Parallel

abbrev Centers (K : Type) := K → Fin 2 → ℝ
abbrev Points (P : Type) := P → Fin 3 → ℝ

variable {K P : Type}

/-- The camera centers are (Cᵢ₁,Cᵢ₂,0), with identity rotations. -/
def projection (C : Centers K) (X : Points P) : Data K P :=
  fun i j k => (X j k.castSucc - C i k) / X j 2

def Front (X : Points P) := ∀ j, 0 < X j 2

variable [Fintype K]

def prediction (a : Offset P) (b : Baseline K) (r : P → ℝ) : Data K P :=
  fun i j k => a j k + b (i,k) * r j

/-- Lift a normalized fit by taking C = -b, X = (a,1)/r. -/
theorem lift (a : Offset P) (b : Baseline K) {r : P → ℝ} (hr : ∀ j, 0 < r j) :
    ∃ C X, Front X ∧ projection C X = prediction a b r := by
  let C : Centers K := fun i k => -b (i,k)
  let X : Points P := fun j => ![a j 0 / r j,a j 1 / r j,(r j)⁻¹]
  refine ⟨C,X,fun j => ?_,?_⟩
  · exact inv_pos.mpr (hr j)
  · funext i j k
    have hn := (hr j).ne'
    fin_cases k
    · change (a j 0 / r j - -b (i,0)) / (r j)⁻¹ = a j 0 + b (i,0) * r j
      field_simp
      ring
    · change (a j 1 / r j - -b (i,1)) / (r j)⁻¹ = a j 1 + b (i,1) * r j
      field_simp
      ring

variable [Fintype P]

theorem unit_scale [Nonempty P] (v : P → ℝ) (hv : ∀ j, 0 < v j) :
    ∃ t : ℝ, 0 < t ∧ positiveUnit (fun j => v j / t) := by
  have hh : 0 < ∑ j, (v j)^2 :=
    Finset.sum_pos (fun j _ => sq_pos_of_pos (hv j)) Finset.univ_nonempty
  have ht := Real.sqrt_pos.mpr hh
  refine ⟨_,ht,fun j => div_pos (hv j) ht,?_⟩
  simp_rw [div_pow]
  rw [← Finset.sum_div,Real.sq_sqrt hh.le,div_self hh.ne']

/-- Subtract the mean center from both centers and points, then scale
    the entire scene by the length of its inverse-depth vector. -/
theorem normalize [Nonempty K] [Nonempty P] (C : Centers K) (X : Points P) (h : Front X) :
    ∃ a b r, Centered b ∧ positiveUnit r ∧ projection C X = prediction a b r := by
  obtain ⟨t,ht,hr⟩ := unit_scale (fun j => (X j 2)⁻¹) (fun j => inv_pos.mpr (h j))
  let m := fun k => (∑ i, C i k) / (Fintype.card K : ℝ)
  let a : Offset P := fun j k => (X j k.castSucc - m k) / X j 2
  let b : Baseline K := WithLp.toLp 2 (fun p => -(C p.1 p.2 - m p.2) * t)
  refine ⟨a,b,_,?_,hr,?_⟩
  · intro k
    change ∑ i, (-(C i k - m k) * t) = 0
    have hm : ∑ i, (C i k - m k) = 0 := mean_zero (fun i => C i k)
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,hm,neg_zero,zero_mul]
  · funext i j k
    change (X j k.castSucc - C i k) / X j 2 =
      (X j k.castSucc - m k) / X j 2 + (-(C i k - m k) * t) * ((X j 2)⁻¹ / t)
    have hn := (h j).ne'
    field_simp
    ring

def worldCost (y : Data K P) (C : Centers K) (X : Points P) :=
  ∑ j, ∑ i, ∑ k, (y i j k - projection C X i j k)^2

def WorldAttained (y : Data K P) :=
  ∃ C X, Front X ∧ ∀ C' X', Front X' → worldCost y C X ≤ worldCost y C' X'

theorem same_cost (y : Data K P) {C : Centers K} {X : Points P}
    {a : Offset P} {b : Baseline K} {r : P → ℝ}
    (h : projection C X = prediction a b r) : worldCost y C X = cost y a b r := by
  rw [worldCost,h]
  rfl

theorem world_iff [Nonempty K] [Nonempty P] (y : Data K P) :
    WorldAttained y ↔ Attained y := by
  constructor
  · rintro ⟨C,X,hX,h⟩
    obtain ⟨a,b,r,hb,hr,he⟩ := normalize C X hX
    refine ⟨a,b,r,hb,hr,fun a' b' r' _ hr' => ?_⟩
    obtain ⟨C',X',hX',he'⟩ := lift a' b' hr'.1
    rw [← same_cost y he,← same_cost y he']
    exact h C' X' hX'
  · rintro ⟨a,b,r,_,hr,h⟩
    obtain ⟨C,X,hX,he⟩ := lift a b hr.1
    refine ⟨C,X,hX,fun C' X' hX' => ?_⟩
    obtain ⟨a',b',r',hb',hr',he'⟩ := normalize C' X' hX'
    rw [same_cost y he,same_cost y he']
    exact h a' b' r' hb' hr'

/-- Positive eigenvector test for uncentered pixels and the original
    three-dimensional points, with no constraints on the planar centers. -/
theorem world_spectral [Nonempty K] [Nonempty P] (y : Data K P) :
    WorldAttained y ↔ ∃ r : EuclideanSpace ℝ P,
      positiveUnit r.ofLp ∧ topDirection (tracksMap (tracks y)) r :=
  (world_iff y).trans (spectral y)

theorem world_positive [Nonempty K] [Nonempty P] (y : Data K P) :
    WorldAttained y ↔ ∃ r : EuclideanSpace ℝ P,
      (∀ j, 0 < r j) ∧ topDirection (tracksMap (tracks y)) r := by
  rw [world_spectral]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr.1,he⟩
  · rintro ⟨r,hr,L,he,hL⟩
    obtain ⟨t,_,ht⟩ := unit_scale r.ofLp hr
    refine ⟨t⁻¹ • r,?_,L,?_,hL⟩
    · have hh : (t⁻¹ • r).ofLp = fun j => r j / t := by
        ext j
        simp [div_eq_mul_inv,mul_comm]
      rw [hh]
      exact ht
    · rw [map_smul,map_smul,he,smul_comm]

end OSG.Parallel
