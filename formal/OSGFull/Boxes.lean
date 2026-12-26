import OSGFull.Farkas
open ObsGeom Matrix Finset
noncomputable section
namespace OSG.Poly

def sides (a b r t : ℝ) : Fin 5 → V3 :=
  ![![0,0,1],![1,0,r-a],![-1,0,r+a],![0,1,t-b],![0,-1,t+b]]
def rhs (j : Fin 5) : ℝ := if j = 0 then 1 else 0
def inside (a b r t : ℝ) (v : V3) :=
  1 ≤ v 2 ∧ |v 0 - a*v 2| ≤ r*v 2 ∧ |v 1 - b*v 2| ≤ t*v 2

theorem sides_iff (a b r t : ℝ) (v : V3) :
    inside a b r t v ↔ ∀ j, rhs j ≤ sides a b r t j ⬝ᵥ v := by
  simp only [inside,abs_le]
  constructor
  · rintro ⟨h,⟨u,w⟩,s,z⟩ j
    fin_cases j <;> simp [sides,rhs,dotProduct,Fin.sum_univ_three] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [sides,rhs,dotProduct,Fin.sum_univ_three] at h0 h1 h2 h3 h4
    exact ⟨h0,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def force (a b r t : ℝ) (w : Fin 5 → ℝ) : V3 :=
  ∑ j, w j • sides a b r t j

theorem work (a b r t : ℝ) (w : Fin 5 → ℝ) (v : V3) :
    force a b r t w ⬝ᵥ v = ∑ j, w j*(sides a b r t j ⬝ᵥ v) := by
  simp only [force,sum_dotProduct,smul_dotProduct,smul_eq_mul]

theorem support (a b r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (w : Fin 5 → ℝ) (hw : ∀ j, 0 ≤ w j) :
    w 0 ≤ edgeMargin (force a b r t w) a b r t := by
  let g := force a b r t w
  obtain ⟨x,y,hx,hy,he⟩ := margin_support g a b r t hr ht
  let v : V3 := ![x,y,1]
  have hv : inside a b r t v := by simpa [inside,v] using And.intro hx hy
  have hh : g ⬝ᵥ v = affineScore g x y := by simp [v,dotProduct,Fin.sum_univ_three,affineScore]
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left ((sides_iff _ _ _ _ _).mp hv j) (hw j)
  rw [← work,hh,he] at h
  simpa [rhs] using h

theorem support_lower (a b r t : ℝ) (v g : V3) (hv : inside a b r t v) :
    v 2 * edgeMargin g a b r t ≤ g ⬝ᵥ v := by
  have hz : 0 < v 2 := lt_of_lt_of_le zero_lt_one hv.1
  have h0 : |v 0/v 2-a| ≤ r := by
    rw [div_sub' hz.ne',abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_comm (v 2)]
    exact hv.2.1
  have h1 : |v 1/v 2-b| ≤ t := by
    rw [div_sub' hz.ne',abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_comm (v 2)]
    exact hv.2.2
  refine (mul_le_mul_of_nonneg_left (box_margin _ _ _ _ _ _ _ h0 h1) hz.le).trans_eq ?_
  rw [affineScore,vec3_dotProduct]
  field_simp

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
variable (c : E → I) (p : E → J) (R : I → M3) (a b r t : E → ℝ)

def scene (u : (I → V3) × (J → V3)) (e : E) := R (c e) *ᵥ (u.2 (p e) - u.1 (c e))
def test : ((I → V3) × (J → V3)) →ₗ[ℝ] (E × Fin 5 → ℝ) where
  toFun u j := sides (a j.1) (b j.1) (r j.1) (t j.1) j.2 ⬝ᵥ scene c p R u j.1
  map_add' u v := by
    funext j
    simp only [scene,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_sub_add_comm,mulVec_add,dotProduct_add]
  map_smul' q u := by
    funext j
    simp [scene,← smul_sub,mulVec_smul,dotProduct_smul]

def feasible := ∃ u, ∀ e, inside (a e) (b e) (r e) (t e) (scene c p R u e)
def margin (f : E → V3) (e : E) :=
  edgeMargin (R (c e) *ᵥ f e) (a e) (b e) (r e) (t e)

theorem certificate (hr : ∀ e, 0 ≤ r e) (ht : ∀ e, 0 ≤ t e) (hR : ∀ i, Proper (R i)) :
    ¬feasible c p R a b r t ↔ ∃ f : E → V3, balanced c p f ∧
      (∀ e, 0 ≤ margin c R a b r t f e) ∧ ∃ e, 0 < margin c R a b r t f e := by
  constructor
  · intro h
    have hn : ¬∃ u, (fun j : E × Fin 5 => rhs j.2) ≤ test c p R a b r t u := by
      rintro ⟨u,hu⟩
      exact h ⟨u,fun e => (sides_iff _ _ _ _ _).mpr fun j => hu (e,j)⟩
    obtain ⟨w,hw,hd,hz⟩ := alternative _ _ hn
    rw [Fintype.sum_prod_type] at hd
    simp [rhs] at hd
    let g := fun e => force (a e) (b e) (r e) (t e) (fun j => w (e,j))
    let f := fun e => (R (c e))ᵀ *ᵥ g e
    have eq (e) : R (c e) *ᵥ f e = g e := by
      unfold f
      rw [mulVec_mulVec,Matrix.mul_eq_one_comm.mp (hR _).1,one_mulVec]
    have hh (e) : w (e,0) ≤ margin c R a b r t f e := by
      rw [margin,eq]
      exact support _ _ _ _ (hr _) (ht _) _ (fun j => hw (e,j))
    refine ⟨f,?_,fun e => (hw _).trans (hh e),?_⟩
    · intro C X
      have ht' := hz (C,X)
      rw [Fintype.sum_prod_type] at ht'
      refine Eq.trans (sum_congr rfl fun e _ => ?_) ht'
      rw [← proper_dot (hR (c e)),eq]
      exact work _ _ _ _ _ _
    · by_contra! hneg
      exact hd.not_ge (sum_nonpos fun e _ => (hh e).trans (hneg e))
  · rintro ⟨f,hf,hg,e,he⟩ ⟨u,hu⟩
    let q := fun j => scene c p R u j
    have bound (j) : (q j) 2 * margin c R a b r t f j ≤ f j ⬝ᵥ (u.2 (p j)-u.1 (c j)) := by
      rw [← proper_dot (hR (c j))]
      exact support_lower _ _ _ _ _ _ (hu j)
    have pos (j) : 0 < (q j) 2 := zero_lt_one.trans_le (hu j).1
    have hh := sum_eq_zero_iff_of_nonneg
      (s := univ) (fun j _ => (mul_nonneg (pos j).le (hg j)).trans (bound j))
    exact (lt_of_lt_of_le (mul_pos (pos e) he) (bound e)).ne' (hh.mp (hf u.1 u.2) e (mem_univ _))
end OSG.Poly
