import OSGFull.Minimum
open Set Filter
open scoped Topology
noncomputable section
namespace OSG.Separation

theorem repeated {f : ℝ → ℝ} {a c : ℝ} (h : HasDerivAt f a 0)
    (he : ∃ᶠ t in 𝓝[≠] (0:ℝ), f t = c) : a = 0 := by
  have hc : f 0 = c := by
    by_contra hn
    obtain ⟨_,hx,hy⟩ := (he.and_eventually (h.continuousAt.continuousWithinAt.eventually_ne hn)).exists
    exact hy hx
  by_contra hn
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).eventually_ne hn
  obtain ⟨t,he',ht'⟩ := (he.and_eventually ht).exists
  apply ht'
  simp [hc,he']

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

def separated (K : X × Y → ℝ) (A : Set X) (B : Set Y) (U : ι → X → ℝ) (V : ι → Y → ℝ) :=
  ∀ x ∈ A, ∀ y ∈ B, ∃ i, K (x,y) = U i x + V i y

def slope (K : X × Y → ℝ) (y d : Y) (x : X) := fderiv ℝ K (x,y) (0,d)

theorem collision {K : X × Y → ℝ} {A : Set X} {B : Set Y} {U : ι → X → ℝ} {V : ι → Y → ℝ}
    (hb : IsOpen B) (hd : ∀ x ∈ A, ∀ y ∈ B, ContDiffAt ℝ 1 K (x,y))
    (h : separated K A B U V) (y : Y) (hy : y ∈ B) (d : Y)
    (p : Option ι → X) (hp : ∀ i, p i ∈ A) :
    ∃ i j, i ≠ j ∧ slope K y d (p i) = slope K y d (p j) := by
  classical
  let F := fun i t => K (p i,y+(t:ℝ) • d)
  have ht : HasDerivAt (fun t : ℝ => y+t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y
  have hf (i : Option ι) : HasDerivAt (F i) (slope K y d (p i)) 0 := by
    exact ((hd _ (hp i) _ hy).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 ((hasDerivAt_const (0:ℝ) (p i)).prodMk ht) (by simp)
  have he : ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ i j : Option ι, ∃ a, i ≠ j ∧
      F i t - F j t = U a (p i) - U a (p j) := by
    apply Eventually.frequently
    have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), y+t • d ∈ B :=
      ht.continuousAt.continuousWithinAt (hb.mem_nhds (by simpa using hy))
    filter_upwards [hn] with t ht'
    choose c hc using fun i => h _ (hp i) _ ht'
    obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    refine ⟨i,j,c j,hn,?_⟩
    unfold F
    rw [hc,hc,he]
    ring
  simp only [frequently_exists] at he
  obtain ⟨i,j,a,he⟩ := he
  exact ⟨i,j,he.exists.choose_spec.1,sub_eq_zero.mp
    (repeated ((hf i).sub (hf j)) (he.mono fun _ hu => hu.2))⟩

theorem uniform {K : X × Y → ℝ} {A : Set X} {B : Set Y} {U : ι → X → ℝ} {V : ι → Y → ℝ}
    (ha : IsPreconnected A) (hb : IsOpen B)
    (hd : ∀ x ∈ A, ∀ y ∈ B, ContDiffAt ℝ 1 K (x,y))
    (h : separated K A B U V) (y : Y) (hy : y ∈ B) (d : Y)
    (x z : X) (hx : x ∈ A) (hz : z ∈ A) :
    slope K y d x = slope K y d z := by
  classical
  let f := slope K y d
  have hc : ContinuousOn f A := by
    intro p hp
    have h1 := ((hd p hp y hy).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((h1.clm_apply (continuousAt_const (y := ((0:X),d)))).comp
      (f := fun p => (p,y)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hle (a b : X) (ha' : a ∈ A) (hb' : b ∈ A) : ¬ f a < f b := by
    intro hlt
    haveI : Infinite (Ioo (f a) (f b)) := (Ioo_infinite hlt).to_subtype
    let e : Option ι ↪ Ioo (f a) (f b) :=
      (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
    have hsub := ha.intermediate_value ha' hb' hc
    choose p hp he using fun i => hsub (Ioo_subset_Icc_self (e i).2)
    obtain ⟨i,j,hij,eq⟩ := collision hb hd h y hy d p hp
    exact hij (e.injective (Subtype.ext ((he i).symm.trans (eq.trans (he j)))))
  exact le_antisymm (le_of_not_gt (hle z x hz hx)) (le_of_not_gt (hle x z hx hz))

theorem rank_one {K : X × Y → ℝ} {A : Set X} {B : Set Y} {U : ι → X → ℝ} {V : ι → Y → ℝ}
    (ha : IsPreconnected A) (hb : IsOpen B) (hc : IsPreconnected B)
    (hd : ∀ x ∈ A, ∀ y ∈ B, ContDiffAt ℝ 1 K (x,y))
    (h : separated K A B U V) :
    ∃ u : X → ℝ, ∃ v : Y → ℝ, ∀ x ∈ A, ∀ y ∈ B, K (x,y) = u x + v y := by
  rcases A.eq_empty_or_nonempty with he|⟨a,ha'⟩
  · exact ⟨0,0,by simp [he]⟩
  rcases B.eq_empty_or_nonempty with he|⟨b,hb'⟩
  · exact ⟨0,0,by simp [he]⟩
  refine ⟨fun x => K (x,b) - K (a,b),fun y => K (a,y),fun x hx y hy => ?_⟩
  let f := fun t => K (x,t)-K (a,t)
  have hf (t : Y) (ht : t ∈ B) : HasFDerivAt f (0 : Y →L[ℝ] ℝ) t := by
    have hs (q : X) (hq : q ∈ A) := ((hd q hq t ht).differentiableAt
      (by norm_num)).hasFDerivAt.comp t ((hasFDerivAt_const q t (𝕜 := ℝ)).prodMk (hasFDerivAt_id t))
    convert (hs x hx).sub (hs a ha') using 1
    ext d
    exact (sub_eq_zero.mpr (uniform ha hb hd h t ht d x a hx ha')).symm
  have eq := hb.is_const_of_fderiv_eq_zero hc
    (show DifferentiableOn ℝ f B from fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).fderiv) hy hb'
  exact sub_eq_iff_eq_add.mp eq
end OSG.Separation
