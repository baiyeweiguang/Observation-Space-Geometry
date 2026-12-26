import OSGFull.Assembly
noncomputable section
open Filter Matrix OSG.Flow
open scoped Topology
namespace OSG.Assembly
variable {n m p k : Type} [Fintype n] [Fintype p] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq p] [DecidableEq k]

theorem second_chain {f : X n → X m} {g : X p → X n} {x : X p}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : X p) :
    DJ (f ∘ g) x v *ᵥ w =
     J f (g x) *ᵥ DJ g x v *ᵥ w + DJ f (g x) (J g x *ᵥ v) *ᵥ (J g x *ᵥ w) := by
  have hg' := hg.differentiableAt (by norm_num)
  let d := fderiv ℝ g
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : DJ g x v *ᵥ w = fderiv ℝ d x v w := by
    funext i
    rw [second_derivative hg]
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i
    have he : fderiv ℝ (fun s => g s i) =ᶠ[𝓝 x] fun s => π.comp (d s) := by
      filter_upwards [hg.eventually (by norm_num)] with s hs
      exact (π.hasFDerivAt.comp s (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h := (hasFDerivAt_const π x (𝕜 := ℝ)).clm_comp hd.hasFDerivAt
    rw [he.fderiv_eq,h.fderiv]
    simp [π,d]
  funext j
  let F := fun z => f z j
  have hF : ContDiffAt ℝ 2 F (g x) := contDiffAt_pi.mp hf j
  have he : fderiv ℝ (F ∘ g) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ F ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.continuousAt.eventually (hF.eventually (by norm_num)),
      hg.eventually (by norm_num)] with y h1 h2
    exact fderiv_comp y (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have h := (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp x hg'.hasFDerivAt).clm_comp hd.hasFDerivAt
  rw [second_derivative (hf.comp x hg),Pi.add_apply,second_derivative hf,hd2,
    applied_J _ _ _ hg',applied_J _ _ _ hg']
  change fderiv ℝ (fderiv ℝ (F ∘ g)) x v w = row F (g x) ⬝ᵥ _ + _
  rw [he.fderiv_eq,h.fderiv,row_dot]
  rfl

theorem closure {f : X n → X m} {g : X p → X n} {x : X p}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (U : Matrix n p ℝ) (V : Matrix n k ℝ)
    (hp : (Vᵀ * ((J f (g x))ᵀ * J f (g x)) * V).PosDef)
    (hL : J g x = lift ((J f (g x))ᵀ * J f (g x)) U V)
    (hw : ∀ v w, ∃ z, DJ g x v *ᵥ w = V *ᵥ z) :
    let R := J f (g x)
    let L := lift (Rᵀ * R) U V
    let S := J (f ∘ g) x
    Sᵀ * S = Lᵀ * (Rᵀ * R) * L ∧
    ∀ u v w : X p, (S *ᵥ u) ⬝ᵥ DJ (f ∘ g) x v *ᵥ w =
      (R *ᵥ L *ᵥ u) ⬝ᵥ DJ f (g x) (L *ᵥ v) *ᵥ (L *ᵥ w) := by
  let R := J f (g x)
  let L := lift (Rᵀ * R) U V
  have hs : J (f ∘ g) x = R * L := by
    apply Matrix.mulVec_injective
    funext u
    rw [applied_J _ _ _ ((hf.comp x hg).differentiableAt (by norm_num)),
      ← mulVec_mulVec, fderiv_comp x (hf.differentiableAt (by norm_num))
        (hg.differentiableAt (by norm_num))]
    change _ = J f (g x) *ᵥ lift _ U V *ᵥ u
    rw [← hL,applied_J _ _ _ (hg.differentiableAt (by norm_num)),
        applied_J _ _ _ (hf.differentiableAt (by norm_num))]
    rfl
  have hy : (R * V)ᵀ * (R * L) = 0 := by
    simpa only [transpose_mul,L,Matrix.mul_assoc] using horizontal (Rᵀ*R) U V hp
  constructor
  · rw [hs,transpose_mul]
    simp only [R,L,Matrix.mul_assoc]
  intro u v w
  obtain ⟨z,hz⟩ := hw v w
  have ho : ((R*L) *ᵥ u) ⬝ᵥ (R *ᵥ V *ᵥ z) = 0 := by
    rw [mulVec_mulVec _ R, dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hy,
      zero_mulVec,zero_dotProduct]
  change (J (f ∘ g) x *ᵥ u) ⬝ᵥ _ = _
  rw [hs,second_chain hf hg,hz,hL,dotProduct_add,ho,zero_add,← mulVec_mulVec]
end OSG.Assembly
