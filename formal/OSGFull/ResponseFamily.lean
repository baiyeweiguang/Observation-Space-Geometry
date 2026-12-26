import OSGFull.ResponsePhysical
import OSGFull.AxialPixelView
open Set OSG.Axial
noncomputable section
namespace OSG.Responses
variable {p n : ℕ} {M : ℝ}

/-- Positive-depth, noiseless images of n tracks seen by p+1 cameras.
    The varying camera moves along the optical axis. The family lives in
    the original pixel array, so code maps act on the measurements. -/
def obstruction (p n : ℕ) (M : ℝ) :=
  ∃ s : Space p, Function.Injective s ∧ ∃ t : Space n,
    (∀ i, t i ∈ window) ∧ ∃ V : Set (Data n p), (∀ y ∈ V, good s M y) ∧
      (∃ U : Set (Space n), IsOpen U ∧ U.Nonempty ∧ U ⊆ score s M t '' V) ∧
      limits V (score s M t)

theorem family (hp : 2 ≤ p) (hn : 0 < n) (hM : 0 < M) (s : Space p)
    (hi : Function.Injective s) (hA : 0 < spread s)
    (hw : ∀ a ∈ Ioo (1:ℝ) 2, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ window,
      ∀ l : ℝ, 0 < l → l < ε → winner s a t l ∧ value p (spread s) a t l < M) :
    obstruction p n M := by
  let w : ℝ := 1 / ((p+1)*(n:ℝ))
  have hw' : 0 < w := by unfold w; positivity
  obtain ⟨a,t,ha,_,ht,hp'⟩ := full_patch (by positivity : (0:ℝ) < p) hA hw' n
  have hs : ∀ i, t i ∈ window := fun i => ⟨(ht i).1.le,(ht i).2.le⟩
  let P (i : Fin n) (l : ℝ) := ∀ u ∈ window, winner s (a i) u l ∧
    value p (spread s) (a i) u l < M
  have hsmall : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℝ, 0 < l → l < ε → P i l := by
    intro i
    obtain ⟨ε,he,hh⟩ := hw _ (ha i)
    exact ⟨ε,he,fun l hl he' u hu => hh u hu l hl he'⟩
  obtain ⟨δ,hδ,hx⟩ := common_radius hsmall
  have hq (x : Space n) (h : x ∈ positive δ) (j : Fin n) (u : ℝ) (hu : u ∈ window) :
      quality s M (obs s (a j) (x j)) u ∧
        best s (obs s (a j) (x j)) u = value p (spread s) (a j) u (x j) / (p+1) :=
    optimal s hM (hx x h j u hu).1 (hx x h j u hu).2
  have hc : Continuous (measure s a) :=
    continuous_pi fun j => (obs_continuous s (a j)).comp (continuous_apply j)
  have he (x : Space n) (h : x ∈ positive δ) :
      score s M t (measure s a x) = average p (spread s) w a t x :=
    mean s M a x t fun i j => ⟨(hq x h j _ (hs i)).1.1,(hq x h j _ (hs i)).2⟩
  refine ⟨s,hi,t,hs,measure s a '' positive δ,?_,realized _ (hp' δ hδ)
    (measure s a) hc.continuousOn (score s M t) he⟩
  rintro _ ⟨x,h,rfl⟩ j
  exact ⟨⟨reference (a j) (x j),noiseless s _ _ (ha j).1 (ha j).2⟩,
    fun u hu => (hq x h j u hu).1⟩

end OSG.Responses
