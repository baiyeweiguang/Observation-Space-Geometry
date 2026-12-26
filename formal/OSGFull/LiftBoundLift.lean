import OSGFull.LiftBoundProject
open Set Polynomial
noncomputable section
namespace OSG.LiftBound
variable {R : Type} [CommRing R]

theorem lift_box (S : Finset R[X]) :
    Guarded (fun e => ∀ t a, a ∈ box → ∃ x : Curve, Continuous x ∧ x t=a ∧
      ∀ q ∈ S, Flat (fun s => value e q s (x s))) := by
  classical
  let prod (T : Finset R[X]) := ∏ q ∈ T, q
  apply ((Guarded.all S (fun q => Projected q q) (fun q _ => project q q)).and
    (Guarded.all S.powerset (fun T e => Projected (prod T) 0 e ∧
      ∀ q ∈ S, Projected (prod T) q e) (fun T _ =>
        (project (prod T) 0).and (Guarded.all S (Projected (prod T)) (fun q _ => project _ q))))).imp
  rintro e _ ⟨hz,hs⟩ t a ha
  let T := S.filter (fun q => ∀ w, q.map (e w) ≠ 0)
  have nz (s) : (prod T).map (e s) ≠ 0 := by
    unfold prod;rw [Polynomial.map_prod,Finset.prod_ne_zero_iff]
    exact fun q h => (Finset.mem_filter.mp h).2 s
  obtain ⟨hg,hr⟩ := hs T (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have g := (hg.resolve_left (fun h => nz t (h t))).2.1
  obtain ⟨x,hx,hb,hxt,hsec⟩ := g.arbitrary t a ha
  refine ⟨x,hx,hxt,fun q hq => ?_⟩
  rcases hsec with h|h
  · exact ((hr q hq).resolve_left (fun h => nz t (h t))).2.2 x h
  rcases hz q hq with h₀|⟨hn,_⟩
  · exact fun _ s _ => by simp [value,h₀]
  intro s _ he
  apply False.elim
  apply h s
  refine ⟨hb s,Or.inr (Or.inr ?_)⟩
  unfold value prod;rw [Polynomial.map_prod,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hq,hn⟩) he

def den : R[X] := X*(1-X)
def num : R[X] := X+X-1
def frac (x : ℝ) := (x+x-1)/(x*(1-x))
theorem frac_surj (a : ℝ) : ∃ x ∈ box, x*(1-x) ≠ 0 ∧ frac x=a := by
  let f (x : ℝ) := x+x-1 - a*(x*(1-x))
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show 0 ∈ Icc (f 0) (f 1) from by norm_num [f])
  have hn : x*(1-x) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h|h
    · simp [f,h] at he
    · rw [sub_eq_zero.mp h |>.symm] at he
      norm_num [f] at he
  exact ⟨x,hx,hn,(div_eq_iff hn).mpr (sub_eq_zero.mp he)⟩

theorem clear_den (q : R[X]) :
    ∃ (u : R[X]) (n : ℕ), ∀ (e : R →+* ℝ) (x : ℝ), x*(1-x) ≠ 0 →
      (u.map e).eval x = (q.map e).eval (frac x) * (x*(1-x))^n := by
  induction q using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨C a * num^n,n,fun e x h => ?_⟩
    simp only [num,frac,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_monomial,
      eval_add,eval_mul,eval_pow,eval_monomial,eval_X,eval_one,eval_C,eval_sub]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero n h)]
  | add p q hp hq =>
    obtain ⟨u,n,hu⟩ := hp
    obtain ⟨v,m,hv⟩ := hq
    refine ⟨u*den^m+v*den^n,n+m,fun e x h => ?_⟩
    have hd : ((den : R[X]).map e).eval x = x*(1-x) := by simp [den]
    rw [Polynomial.map_add,eval_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_pow,eval_mul,eval_mul,eval_pow,eval_pow,hd,hu e x h,hv e x h,
      Polynomial.map_add,eval_add,pow_add]
    ring

theorem lift_scalar (S : Finset R[X]) :
    Guarded (fun e => ∀ t a, ∃ x : Curve, Continuous x ∧ x t=a ∧
      ∀ q ∈ S, Flat (fun s => value e q s (x s))) := by
  classical
  choose u n hu using (clear_den (R := R))
  apply (lift_box (insert den (S.image u))).imp
  intro e _ h t a
  obtain ⟨b,hb,hn,hf⟩ := frac_surj a
  obtain ⟨x,hx,hxt,hs⟩ := h t b hb
  have hd (s) : x s*(1-x s) ≠ 0 := by
    intro he
    have h₁ := hs den (Finset.mem_insert_self _ _) s t
      (by simpa [value,den] using he)
    exact hn (by simpa [value,den,hxt] using h₁)
  refine ⟨fun s => frac (x s),?_,by dsimp only;rw [hxt,hf],?_⟩
  · unfold frac
    exact ((hx.add hx).sub continuous_const).div (hx.mul (continuous_const.sub hx)) hd
  intro q hq r s he
  have he' : value e (u q) r (x r) = 0 := by
    rw [value,hu q (e r) (x r) (hd r)]
    exact mul_eq_zero_of_left he _
  have hz : value e (u q) s (x s) = 0 :=
    hs (u q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u hq)) r s he'
  rw [value,hu q (e s) (x s) (hd s)] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (hd s))

end OSG.LiftBound
