import OSGFull.DimBoundDecoder
open Set
noncomputable section
namespace OSG.DimBound
variable {d k P : ℕ}

/-- The first d coordinates are the real code. The remaining k coordinates
are the test pose, which is fixed independently of the data. -/
def attach (x : Space d) (v : Space k) : Space (d+k) :=
  fun i => if h : i.val < d then x ⟨i.val,h⟩ else v ⟨i.val-d,by omega⟩

theorem substitute (p : Poly (d+k)) (v : Space k) :
    ∃ q : Poly d, ∀ x z, eval p (attach x v) z = eval q x z := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c,fun _ _ => by simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨w,hw⟩ := hq
    refine ⟨u+w,fun x z => ?_⟩
    unfold eval at hu hw ⊢
    rw [map_add,hu,hw,map_add]
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    have h : ∃ q : Poly d, ∀ x z, i.elim z (attach x v) = eval q x z := by
      cases i with
      | none => exact ⟨MvPolynomial.X none,fun _ _ => by simp [eval]⟩
      | some i =>
        by_cases hi : i.val < d
        · exact ⟨MvPolynomial.X (some ⟨i.val,hi⟩),fun _ _ => by simp [eval,attach,hi]⟩
        · exact ⟨MvPolynomial.C (v ⟨i.val-d,by omega⟩),fun _ _ => by simp [eval,attach,hi]⟩
    obtain ⟨q,hq⟩ := h
    refine ⟨u*q,fun x z => ?_⟩
    unfold eval at hu hq ⊢
    rw [map_mul,hu,MvPolynomial.eval_X,hq,map_mul]

theorem Semi.at_test {F : Space (d+k) → ℝ → Prop} (h : Semi F) (v : Space k) :
    Semi (fun x z => F (attach x v) z) := by
  induction h with
  | zero p =>
    obtain ⟨q,hq⟩ := substitute p v
    simp only [hq]; exact .zero q
  | pos p =>
    obtain ⟨q,hq⟩ := substitute p v
    simp only [hq]; exact .pos q
  | conj _ _ ih jh => exact .conj ih jh
  | disj _ _ ih jh => exact .disj ih jh
  | neg _ ih => exact .neg ih

theorem test_decoder {T : Type} [Finite T] {X : Type*} {V : Set X} {U : Set (Space P)}
    (ho : IsOpen U) (hu : U.Nonempty) (response : X → Space P)
    (hU : U ⊆ response '' V) (choice : X → T) (encode : X → Space d)
    (poses : Fin P → Space k) (graph : T → Space (d+k) → ℝ → Prop)
    (hs : ∀ t, Semi (graph t))
    (he : ∀ x ∈ V, ∀ i z, graph (choice x) (attach (encode x) (poses i)) z ↔ z = response x i) :
    P ≤ d := by
  refine finite_templates ho hu (fun t i p z => graph t (attach p (poses i)) z)
    (fun t i => Semi.at_test (d := d) (hs t) (poses i)) (fun y hy => ?_)
  obtain ⟨x,hx,rfl⟩ := hU hy
  exact ⟨choice x,encode x,he x hx⟩

end OSG.DimBound
