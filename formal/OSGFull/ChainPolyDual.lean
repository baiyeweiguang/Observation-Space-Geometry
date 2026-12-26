import OSGFull.ChainPolyApprox
open Finset MvPolynomial
noncomputable section
namespace OSG.ChainPoly
variable {ι Z : Type} {T : ℕ}
abbrev Node (T : ℕ) := Fin (T+1)
abbrev Stage (ι Z : Type) (T : ℕ) := Fin T → V ι → V ι → Z → ℝ
abbrev Plan (ι Z : Type) (T : ℕ) := (Node T → V ι) × (Fin T → Z)
abbrev Prices (ι : Type) (T : ℕ) := Node T → V ι → ℝ

def domain (K : Node T → Set (V ι)) (S : Fin T → Set Z) : Set (Plan ι Z T) :=
  {w | (∀ i, w.1 i ∈ K i) ∧ ∀ i, w.2 i ∈ S i}

def entry (L : Stage ι Z T) (w : Plan ι Z T) (i : Fin T) :=
  L i (w.1 i.castSucc) (w.1 i.succ) (w.2 i)
def cost (L : Stage ι Z T) (w : Plan ι Z T) := ∑ i, entry L w i

def shift (L : Stage ι Z T) (M : Prices ι T) : Stage ι Z T :=
  fun i x y z => L i x y z + M i.castSucc x - M i.succ y

def values (K : Node T → Set (V ι)) (S : Fin T → Set Z) (L : Stage ι Z T) (i : Fin T) :=
  {r | ∃ x ∈ K i.castSucc, ∃ y ∈ K i.succ, ∃ z ∈ S i, L i x y z = r}

def dual (K : Node T → Set (V ι)) (S : Fin T → Set Z) (L : Stage ι Z T) (M : Prices ι T) :=
  ∑ i, sInf (values K S (shift L M) i)

def read (P : Node T → Poly ι) : Prices ι T := fun i x => eval x (P i)

theorem telescope (L : Stage ι Z T) (M : Prices ι T) (w : Plan ι Z T) :
    cost (shift L M) w = cost L w + M 0 (w.1 0) - M (Fin.last T) (w.1 (Fin.last T)) := by
  have h := (Fin.sum_univ_succ (fun i => M i (w.1 i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => M i (w.1 i)))
  simp only [cost,entry,shift,sum_sub_distrib,sum_add_distrib]
  linarith

theorem exact_dual (K : Node T → Set (V ι)) (S : Fin T → Set Z) (L : Stage ι Z T)
    (M : Prices ι T) (a : Plan ι Z T) (ha : a ∈ domain K S)
    (h₀ : M 0 = 0) (hT : M (Fin.last T) = 0)
    (d : Fin T → ℝ) (ht : ∑ i, d i = cost L a)
    (hb : ∀ i, ∀ x ∈ K i.castSucc, ∀ y ∈ K i.succ, ∀ z ∈ S i,
        d i ≤ shift L M i x y z) :
    dual K S L M = cost L a ∧ cost L a = sInf (cost L '' domain K S) := by
  have he (w) : cost (shift L M) w = cost L w := by simp [telescope,h₀,hT]
  have hs (w) (hw : w ∈ domain K S) (i : Fin T) : d i ≤ entry (shift L M) w i :=
    hb i _ (hw.1 _) _ (hw.1 _) _ (hw.2 _)
  have ho : ∀ i ∈ univ, d i = entry (shift L M) a i :=
    (sum_eq_sum_iff_of_le (fun i _ => hs a ha i)).mp (ht.trans (he a).symm)
  constructor
  · rw [dual,← ht]
    refine sum_congr rfl fun i hi => IsLeast.csInf_eq ?_
    refine ⟨⟨_,ha.1 _,_,ha.1 _,_,ha.2 _,(ho i hi).symm⟩,?_⟩
    rintro _ ⟨x,hx,y,hy,z,hz,rfl⟩
    exact hb _ _ hx _ hy _ hz
  · symm
    refine IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ ha,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [← ht,← he w]
    exact sum_le_sum fun i _ => hs _ hw i

variable [Fintype ι]
theorem price_approx (K : Node T → Set (V ι)) (hK : ∀ i, IsCompact (K i))
    (M : Prices ι T) (a : Node T → V ι) (h₀ : M 0 = 0) (hT : M (Fin.last T) = 0)
    (hc : ∀ i, ContinuousOn (M i) (K i)) (hs : ∀ i, ContDiffAt ℝ 2 (M i) (a i))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Node T → Poly ι, P 0 = 0 ∧ P (Fin.last T) = 0 ∧
      ∀ i, ∀ x ∈ K i, |read P i x - M i x| ≤ δ * rad (a i) x := by
  choose Q hQ using fun i => weighted (K i) (hK i) (M i) (a i) (hc i) (hs i) δ hδ
  refine ⟨fun i => if i=0 ∨ i=Fin.last T then 0 else Q i,by simp,by simp,?_⟩
  intro i x hx
  simp only [read]
  split
  · rename_i h
    have hz : M i = 0 := h.elim (fun e => e ▸ h₀) (fun e => e ▸ hT)
    simp only [hz,map_zero,Pi.zero_apply,sub_self,abs_zero]
    exact mul_nonneg hδ.le (radius_nonneg _ _)
  exact hQ i x hx

theorem certificate (K : Node T → Set (V ι)) (S : Fin T → Set Z)
    (hK : ∀ i, IsCompact (K i)) (L : Stage ι Z T)
    (a : Plan ι Z T) (ha : a ∈ domain K S) (M : Prices ι T)
    (h₀ : M 0 = 0) (hT : M (Fin.last T) = 0)
    (hc : ∀ i, ContinuousOn (M i) (K i)) (hs : ∀ i, ContDiffAt ℝ 2 (M i) (a.1 i))
    (δ : ℝ) (hδ : 0 < δ) (d : Fin T → ℝ) (ht : ∑ i, d i = cost L a)
    (hb : ∀ i, ∀ x ∈ K i.castSucc, ∀ y ∈ K i.succ, ∀ z ∈ S i,
      d i + δ * (rad (a.1 i.castSucc) x + rad (a.1 i.succ) y) ≤ shift L M i x y z) :
    ∃ P : Node T → Poly ι, P 0 = 0 ∧ P (Fin.last T) = 0 ∧
      dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S) := by
  obtain ⟨P,hp,hq,he⟩ := price_approx K hK M a.1 h₀ hT hc hs δ hδ
  refine ⟨P,hp,hq,exact_dual K S L (read P) a ha ?_ ?_ d ht ?_⟩
  · funext x; simp [read,hp]
  · funext x; simp [read,hq]
  intro i x hx y hy z hz
  have h := hb i x hx y hy z hz
  unfold shift at h ⊢
  linarith [(abs_le.mp (he _ x hx)).1,(abs_le.mp (he _ y hy)).2]

end OSG.ChainPoly
