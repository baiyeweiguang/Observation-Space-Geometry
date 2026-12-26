import OSGFull.LocalTemplate
open Matrix OSG.LocalFamily ObsGeom Finset Set Filter
open scoped Topology
noncomputable section
namespace OSG.Wheel
abbrev N (n : ℕ) := Fin (n+1)
abbrev Node (n : ℕ) := N n × Fin 4
abbrev GroupPix := Bool → Image Empty Empty
abbrev Data (n : ℕ) := N n → GroupPix
abbrev Model3 := Model Empty Empty
abbrev Array3 := Fin 3 → V3
abbrev Field (n : ℕ) := Node n → Array3
abbrev Tracks (n : ℕ) := N n → Bool → Point Empty → V3
abbrev World (n : ℕ) := (Node n → V3) × (Node n → V3) × Tracks n
abbrev Face := Camera Empty
variable {n : ℕ}

def nxt (i : N n) : N n := i+1
def headAt (i : N n) (b : Bool) : N n := if b then nxt i else i
def sensor (i : N n) (b : Bool) (c : Face) : Node n :=
  Sum.elim ![(headAt i b,0),(i,1),(i,if b then 3 else 2)] Empty.elim c

def block (R : Field n) (T : Node n → V3) (P : Tracks n) (i : N n) (b : Bool) : Model3 :=
  (R ∘ sensor i b,T ∘ sensor i b,P i b)
def output (s : Model3) := picture (samples s)

def agrees (S : Finset (Node n)) (x y : Data n) : Prop :=
  ∀ i b c, sensor i b c ∈ S → ∀ j l, x i b (c,j,l) = y i b (c,j,l)

def reads (P : Data n → Prop) (k : ℕ) : Prop :=
  ∃ S : Finset (Node n), S.card ≤ k ∧ ∀ x y, agrees S x y → (P x ↔ P y)

theorem unused (S : Finset (Node n)) (hk : 2*S.card ≤ n) :
    ∃ i : N n, ∀ b c, sensor i b c ∉ S := by
  let A := S.image Prod.fst
  let B := S.image (fun c => c.1-1)
  have h : (A ∪ B).card < Fintype.card (N n) := by
    have ha : A.card ≤ S.card := Finset.card_image_le
    have hb : B.card ≤ S.card := Finset.card_image_le
    have hu := Finset.card_union_le A B
    rw [Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Finset (N n)).card by simpa using h)
  have hs (j : Fin 4) : (i,j) ∉ S := fun e => hi.2
    (mem_union_left B (mem_image.mpr ⟨(i,j),e,rfl⟩))
  have ht : (nxt i,0) ∉ S := fun e => hi.2
    (mem_union_right A (mem_image.mpr ⟨(nxt i,0),e,by simp [nxt]⟩))
  refine ⟨i,?_⟩
  rintro b (c|c)
  · cases b <;> fin_cases c <;> first | exact hs _ | exact ht
  · exact c.elim

def after (g : N n) (v : Node n) : Prop := g < v.1 ∨ (v.1 = 0 ∧ v.2 = 0)
instance (g : N n) (v : Node n) : Decidable (after g v) := by unfold after; infer_instance

theorem next_side (i g : N n) (h : i ≠ g) :
    after g (nxt i,0) ↔ g < i := by
  unfold after nxt
  simp only [and_true, Fin.lt_def, Fin.ext_iff, Fin.val_zero, Fin.val_add_one]
  have hn : i.val ≠ g.val := by simpa [Fin.ext_iff] using h
  have hlast : (Fin.last n).val = n := rfl
  split <;> omega

theorem conflict {X : Type} [TopologicalSpace X] (f : X → Data n) (a : X)
    (U : Set X) (y : ℝ → Data n) (h : Tendsto y (𝓝[≠] 0) (𝓝 (f a)))
    (bad : ∀ᶠ t in 𝓝[≠] (0:ℝ), y t ∉ f '' U)
    (fill : ∀ V ∈ 𝓝 (f a), ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ z ∈ U, f z ∈ V ∧ ∀ j, j ≠ i → f z j = y t j)
    (k : ℕ) (hk : 2*k ≤ n) (L : Type) (p : L → Data n → Prop)
    (hp : ∀ j, reads (p j) k) :
    ¬ (∀ᶠ d in 𝓝 (f a), d ∈ f '' U ↔ ∀ j, p j d) := by
  intro eq
  have good : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ∃ z ∈ U, (∀ j, j ≠ i → f z j = y t j) ∧
      ∀ j, p j (f z) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [fill {d | d ∈ f '' U ↔ ∀ j, p j d} eq i] with t ht
    obtain ⟨z,hz,hh,hy⟩ := ht
    exact ⟨z,hz,hy,hh.mp ⟨z,hz,rfl⟩⟩
  obtain ⟨t,ht,he,hg⟩ := (bad.and ((h.eventually eq).and good)).exists
  apply ht
  apply he.mpr
  intro j
  obtain ⟨S,hs,hl⟩ := hp j
  obtain ⟨i,hi⟩ := unused S (by omega)
  obtain ⟨z,_,hz,hp'⟩ := hg i
  apply (hl _ _ _).mp (hp' j)
  intro l b c hc u v
  rw [hz l (fun e => hi b c (e ▸ hc))]

end OSG.Wheel
