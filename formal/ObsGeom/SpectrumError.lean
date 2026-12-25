import ObsGeom.SpectrumAlgebra
import ObsGeom.SpectrumCut
/-! A one-sided simulation of attained thresholds. It is stable under
    merging and projection. Apply in both directions for two-sided errors. -/
noncomputable section
namespace ObsGeom
open Finset
variable {S Y I : Type*}

def seSim (A B : S → ℝ → Prop) (e : ℝ) := ∀ s t, A s t → B s (t+e)

def seForget (A : S × Y → ℝ → Prop) (s : S) (t : ℝ) := ∃ u, A (s,u) t

theorem se_merge {A B C D : S → ℝ → Prop} {e f : ℝ}
    (h : seSim A B e) (k : seSim C D f) : seSim (bcJoin A C) (bcJoin B D) (e+f) := by
  rintro s t ⟨u,v,hu,hv,ht⟩
  exact ⟨u+e,v+f,h _ _ hu,k _ _ hv,by linarith⟩

theorem se_hidden {A B : S × Y → ℝ → Prop} {e : ℝ} (h : seSim A B e) :
    seSim (seForget A) (seForget B) e := by
  rintro s t ⟨y,hy⟩
  exact ⟨y,h _ _ hy⟩

theorem se_chain {A B C : S → ℝ → Prop} {e f : ℝ} (h : seSim A B e)
    (k : seSim B C f) : seSim A C (e+f) := by
  intro s t ht
  rw [← add_assoc]
  exact k _ _ (h _ _ ht)

theorem se_ratio {a b u v A B : S → ℝ → Prop} (r : ℝ)
    (h : ∀ s t, a s t → b s (r*t)) (k : ∀ s t, u s t → v s (r*t))
    (hr : 0 ≤ r) (ha : A = bcJoin a u) (hb : B = bcJoin b v) :
    ∀ s t, A s t → B s (r*t) := by
  subst A
  subst B
  rintro s t ⟨c,d,hc,hd,ht⟩
  refine ⟨_,_,h _ _ hc,k _ _ hd,?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ht hr

variable [Fintype I]

theorem se_l1 (a b x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |saEval a x-saEval b x| ≤ ∑ i, |a i-b i| := by
  unfold saEval
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx _)

theorem se_cover (A B : Set (I → ℝ)) (g : S → I → ℝ)
    (hg : ∀ s i, |g s i| ≤ 1) (e : ℝ)
    (h : ∀ a ∈ A, ∃ b ∈ B, ∑ i, |a i-b i| ≤ e) :
    seSim (fun s => saBelow A (g s)) (fun s => saBelow B (g s)) e := by
  rintro s t ⟨a,ha,ht⟩
  obtain ⟨b,hb,he⟩ := h a ha
  have hh := (abs_le.mp ((se_l1 a b _ (hg s)).trans he)).1
  exact ⟨b,hb,by linarith⟩

theorem se_global {a b e : ℝ} {A B : S → ℝ → Prop}
    (h : seSim A B e) (ha : ∀ t, a < t → ∃ s, A s t)
    (hb : ∀ s t, B s t → b ≤ t) : b ≤ a+e := by
  by_contra! hn
  obtain ⟨t,ht,hu⟩ := exists_between (show a < b-e by linarith)
  obtain ⟨s,hs⟩ := ha t ht
  have hh := hb _ _ (h s t hs)
  linarith

end ObsGeom
