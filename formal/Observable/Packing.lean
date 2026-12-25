import Observable.Access
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
namespace Observable
noncomputable section
open Finset
variable {E I : Type*} [DecidableEq E]

def load (w : E → ℕ) (A : Finset E) := ∑ e ∈ A, w e

theorem load_modular (w : E → ℕ) (A B : Finset E) :
    load w (A ∪ B)+load w (A ∩ B)=load w A+load w B := sum_union_inter

theorem tight_union (w : E → ℕ) (b : Finset E → ℕ) (A B : Finset E)
    (a : load w A=b A) (d : load w B=b B)
    (i : load w (A ∩ B)≤b (A ∩ B)) (u : load w (A ∪ B)≤b (A ∪ B))
    (s : b (A ∪ B)+b (A ∩ B)≤b A+b B) : load w (A ∪ B)=b (A ∪ B) := by
  have h := load_modular w A B
  omega

theorem maximal_disjoint (C : Finset E → Prop)
    (h : ∀ A B,C A → C B → ¬ Disjoint A B → C (A ∪ B))
    (A B : Finset E) (a : C A) (b : C B)
    (ma : ∀ T,C T → A ⊆ T → T=A) (mb : ∀ T,C T → B ⊆ T → T=B)
    (ne : A≠B) : Disjoint A B := by
  by_contra n
  have u := h A B a b n
  exact ne ((ma _ u subset_union_left).symm.trans (mb _ u subset_union_right))

theorem has_maximal [Fintype E] (C : Finset E → Prop) (e : E)
    (a : ∃ A,C A ∧ e ∈ A) :
    ∃ A,C A ∧ e∈A ∧ ∀ T,C T → A ⊆ T → T=A := by
  classical
  obtain ⟨T,h,k⟩ := a
  let s := univ.filter (fun A : Finset E => C A ∧ e ∈ A)
  obtain ⟨M,hm,largest⟩ := exists_max_image s card
    ⟨T,mem_filter.mpr ⟨mem_univ _,h,k⟩⟩
  obtain ⟨t,u⟩ := (mem_filter.mp hm).2
  refine ⟨M,t,u,?_⟩
  intro A ha sub
  exact (eq_of_subset_of_card_le sub (largest A
    (mem_filter.mpr ⟨mem_univ _,ha,sub u⟩))).symm

theorem block_weight (w : E → ℕ) (S : Finset I) (B : I → Finset E)
    (dis : (↑S : Set I).PairwiseDisjoint B) :
    load w (S.biUnion B)=∑ i ∈ S, load w (B i) := sum_biUnion dis

theorem primal_dual (w : E → ℕ) (b : Finset E → ℕ) (S T : Finset I)
    (B : I → Finset E) (dis : (↑S : Set I).PairwiseDisjoint B)
    (dt : (↑T : Set I).PairwiseDisjoint B)
    (cover : S.biUnion B=T.biUnion B)
    (tight : ∀ i ∈ S, load w (B i)=b (B i))
    (pack : ∀ i ∈ T, load w (B i)≤b (B i)) :
    ∑ i ∈ S,b (B i) ≤ ∑ i ∈ T,b (B i) := by
  rw [← sum_congr rfl tight,← block_weight w S B dis,cover,block_weight w T B dt]
  exact sum_le_sum pack

theorem vertex_capacity {V : Type*} [DecidableEq V] (A B : Finset V)
    (h : 2≤(A ∩ B).card) :
    (3*(A ∪ B).card-4)+(3*(A ∩ B).card-4)=(3*A.card-4)+(3*B.card-4) := by
  have a : (A ∩ B).card≤A.card := card_le_card inter_subset_left
  have b : (A ∩ B).card≤B.card := card_le_card inter_subset_right
  have c : A.card≤(A ∪ B).card := card_le_card subset_union_left
  have t := card_union_add_card_inter A B
  omega

end
end Observable
