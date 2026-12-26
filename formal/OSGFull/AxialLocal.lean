import OSGFull.AxialStationary
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial

def invDepth (p A a : ℝ) (z : ℝ × ℝ) := optimum p A a z.1 z.2
def profile (p A a : ℝ) (z : ℝ × ℝ) := value p A a z.1 z.2

theorem a_in_box {a : ℝ} (ha : 1 < a) (hb : a < 2) : a ∈ box :=
  ⟨by linarith,by linarith⟩

theorem localize (p A a t : ℝ) (hp : 0 < p) (hA : 0 < A) (ha : a < 2)
    (P : (ℝ × ℝ) × ℝ → Prop) (hP : ∀ᶠ z in 𝓝 ((t,0),a), P z) :
    ∀ᶠ z in 𝓝 (t,(0:ℝ)), ∀ r ∈ box, surface p A a (z,r) ≤ surface p A a (z,a) → P (z,r) := by
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hP
  let N := V ∪ {z | surface p A a (z.1,a) < surface p A a z}
  have hc := (surface_smooth p A a hp ha).continuous
  have hn : IsOpen N :=
    ho.union (isOpen_lt (hc.comp (continuous_fst.prodMk continuous_const)) hc)
  have hs : {(t,(0:ℝ))} ×ˢ box ⊆ N := by
    rintro ⟨z,r⟩ ⟨hz,_⟩
    have he : z = (t,0) := hz
    subst z
    by_cases h : r = a
    · subst r; exact .inl hv
    right
    simp only [mem_setOf_eq,surface,loss,zero_mul,add_zero,sub_self,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  obtain ⟨U,W,hU,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hn hs
  filter_upwards [hU.mem_nhds (h₁ (mem_singleton _))] with z hz r hr hle
  exact hV ((h₃ (show (z,r) ∈ U ×ˢ W from ⟨hz,h₂ hr⟩)).resolve_right (not_lt.mpr hle))

theorem local_box (p A a t : ℝ) (hp : 0 < p) (hA : 0 < A) (ha : 1 < a) (hb : a < 2) :
    invDepth p A a (t,0) = a ∧ ContDiffAt ℝ ω (invDepth p A a) (t,0) ∧
    ∀ᶠ z in 𝓝 (t,(0:ℝ)), invDepth p A a z ∈ Ioo (3/4) (9/4) ∧
      ∀ r ∈ box, IsMinOn (loss p A a z.1 z.2) box r → invDepth p A a z = r := by
  obtain ⟨g,hg,hc,hu⟩ := stationary_branch p A a t hp hA hb
  have he : ∀ᶠ z in 𝓝 ((t,(0:ℝ)),a), z.2 ∈ Ioo (3/4:ℝ) (9/4) :=
    (continuous_snd.tendsto ((t,(0:ℝ)),a)).eventually
      (show ∀ᶠ y in 𝓝 a, y ∈ Ioo (3/4:ℝ) (9/4) from Ioo_mem_nhds (by linarith) (by linarith))
  have hl := localize p A a t hp hA hb _ (he.and hu)
  have hmin : ∀ᶠ z in 𝓝 (t,(0:ℝ)),
      ∀ r ∈ box, IsMinOn (loss p A a z.1 z.2) box r → r ∈ Ioo (3/4) (9/4) ∧ g z = r := by
    filter_upwards [hl] with z hz r hr hm
    obtain ⟨hi,hi'⟩ := hz r hr (hm (a_in_box ha hb))
    refine ⟨hi,hi' ?_⟩
    rw [radial _ _ _ _ _ _ hp hb]
    exact (hm.isLocalMin (Icc_mem_nhds hi.1 hi.2)).deriv_eq_zero
  have hopt : ∀ᶠ z in 𝓝 (t,(0:ℝ)), invDepth p A a z ∈ Ioo (3/4) (9/4) ∧
      g z = invDepth p A a z := by
    filter_upwards [hmin] with z hz
    obtain ⟨h1,h2⟩ := optimum_spec p A a z.1 z.2 hp hb
    exact hz _ h1 h2
  refine ⟨hopt.self_of_nhds.2.symm.trans hg,
    hc.congr_of_eventuallyEq (hopt.mono (fun _ h => h.2.symm)),?_⟩
  filter_upwards [hopt,hmin] with z hz hm
  exact ⟨hz.1,fun r hr h => hz.2.symm.trans (hm r hr h).2⟩

end OSG.Axial
