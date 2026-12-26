import OSGFull.TrainMiddle
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def CutUpper (K : Pose I → ℝ) (S : Boxes I) (s : Finset I) :=
  Growth (fun J ε => Cut K S s J 0 ε)

def OrderUpper (K : Pose I → ℝ) (S : Boxes I) (k : ℕ) :=
  Growth (fun J ε => ∀ e : Fin k ≃ I, Model K S e J 0 ε)

theorem Growth.best {P : Type → ℝ → Prop} {r s : ℕ} (h : Growth P r) (h' : Growth P s) :
    Growth P (min r s) := by
  rcases le_total r s with hle|hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

theorem power_count (n r : ℕ) (C ε : ℝ)
    (hn : (n:ℝ) ≤ C * (Real.sqrt ε)⁻¹ ^ 6) :
    ((n ^ r : ℕ) : ℝ) ≤ C ^ r * (Real.sqrt ε)⁻¹ ^ (6*r) := by
  rw [Nat.cast_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hn r

variable [Fintype I] {K : Pose I → ℝ} {S : Boxes I}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {W : Set Z} {L : I → Camera × Z → ℝ}

theorem shared_upper (h : Latent K S W L) (hs : Windows S) :
    (∀ s, CutUpper K S s (Module.finrank ℝ Z)) ∧
    ∀ k, 0 < k → OrderUpper K S k (Module.finrank ℝ Z) := by
  obtain ⟨C,hC,hnet⟩ := h.shared hs
  constructor
  · intro s
    refine ⟨C,hC,?_⟩
    intro ε hε hε'
    obtain ⟨m,hm,hcount,f,hf⟩ := hnet ε hε hε'
    letI : NeZero m := ⟨hm.ne'⟩
    exact ⟨m,hm,hcount,hf.cut s⟩
  · intro k hk
    refine ⟨C,hC,?_⟩
    intro ε hε hε'
    obtain ⟨m,hm,hcount,f,hf⟩ := hnet ε hε hε'
    exact ⟨m,hm,hcount,fun e => hf.model hs e hk⟩

variable [Nonempty I]

theorem ambient_upper (K : Pose I → ℝ) (S : Boxes I) (hs : Windows S)
    (h : ∀ x ∈ box S, ContDiffAt ℝ 2 K x) :
    (∀ s, CutUpper K S s (6*s.card)) ∧ ∀ k, 0 < k → OrderUpper K S k (6*(k/2)) := by
  classical
  obtain ⟨C,hC,hnet⟩ := ambient K S hs h
  have hc : ContinuousOn K (box S) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  constructor
  · intro s
    refine ⟨C ^ s.card,by positivity,?_⟩
    intro ε hε hε'
    obtain ⟨m,hm,hcount,f,hf⟩ := hnet ε hε hε'
    letI : NeZero m := ⟨hm.ne'⟩
    let a : (s → Fin m) ≃ Fin (m^s.card) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_fin])
    exact ⟨m^s.card,by positivity,power_count m s.card C ε hcount,(hf.cut hs hc s).change a⟩
  · intro k hk
    refine ⟨C ^ (k/2),by positivity,?_⟩
    intro ε hε hε'
    obtain ⟨m,hm,hcount,f,hf⟩ := hnet ε hε hε'
    letI : NeZero m := ⟨hm.ne'⟩
    let a : Packet k (Fin m) ≃ Fin (m^(k/2)) := Fintype.equivOfCardEq (by
      simp [Packet])
    exact ⟨m^(k/2),by positivity,power_count m (k/2) C ε hcount,
      fun e => (hf.model hs hc e hk).change a⟩

def small (s : Finset I) := min s.card (Fintype.card I - s.card)

theorem upper (K : Pose I → ℝ) (S : Boxes I) (hs : Windows S)
    (h : ∀ x ∈ box S, ContDiffAt ℝ 2 K x) (hl : Latent K S W L) :
    (∀ s, CutUpper K S s (min (Module.finrank ℝ Z) (6 * small s))) ∧
    ∀ k, 0 < k → OrderUpper K S k (min (Module.finrank ℝ Z) (6*(k/2))) := by
  classical
  obtain ⟨h₁,h₂⟩ := shared_upper hl hs
  obtain ⟨h₃,h₄⟩ := ambient_upper K S hs h
  refine ⟨fun s => Growth.best (h₁ s) ?_,fun k hk => Growth.best (h₂ k hk) (h₄ k hk)⟩
  rw [small,show 6 * min s.card (Fintype.card I - s.card) =
    min (6*s.card) (6*(Fintype.card I - s.card)) by omega]
  apply Growth.best (h₃ s)
  rw [← Finset.card_compl s]
  obtain ⟨C,hC,hc⟩ := h₃ sᶜ
  refine ⟨C,hC,?_⟩
  intro ε hε he
  obtain ⟨m,hm,hcount,hcut⟩ := hc ε hε he
  exact ⟨m,hm,hcount,hcut.compl⟩

end OSG.Train
