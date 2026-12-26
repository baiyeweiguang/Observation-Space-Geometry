import ObsGeom.BoundaryOpen
import Mathlib.Data.ENNReal.Operations
noncomputable section
open Set
open scoped ENNReal
namespace OSG.Values
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def value (f : X → ℝ≥0∞) (V : Set X) := ⨅ x : V, f x
def low (f : X → ℝ≥0∞) (x : X) :=
  ⨆ U : {V : Set X // IsOpen V ∧ x ∈ V}, value f U.val
def up (f : X → ℝ≥0∞) (x : X) :=
  ⨅ U : {V : Set X // IsOpen V ∧ x ∈ V}, ⨆ y : U.val, f y

theorem low_le (f : X → ℝ≥0∞) (x : X) : low f x ≤ f x :=
  iSup_le fun V => iInf_le_of_le (⟨x,V.property.2⟩ : V.val) le_rfl

theorem le_up (f : X → ℝ≥0∞) (x : X) : f x ≤ up f x :=
  le_iInf fun V => le_iSup_of_le (⟨x,V.property.2⟩ : V.val) le_rfl

theorem up_is (f : X → ℝ≥0∞) : UpperSemicontinuous (up f) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U,hU⟩ := iInf_lt_iff.mp (show up f x < r from hx)
  refine ⟨U.val,?_,U.property⟩
  intro y hy
  change up f y < r
  exact lt_of_le_of_lt (iInf_le_of_le (⟨U.val,U.property.1,hy⟩ : {V : Set X // IsOpen V ∧ y ∈ V}) le_rfl) hU

theorem up_low_le {f : X → ℝ≥0∞} (hf : UpperSemicontinuous f) (x : X) :
    up (low f) x ≤ f x := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  exact iInf_le_of_le ⟨_,hf.isOpen_preimage r,hr⟩
    (iSup_le fun y => (low_le f y).trans (show f y < r from y.property).le)

omit [TopologicalSpace X] in
theorem value_mono {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (V : Set X) :
    value f V ≤ value g V := iInf_mono fun x => h x

theorem one_side (f g : X → ℝ≥0∞) (hg : UpperSemicontinuous g) {V : Set X}
    (hv : IsOpen V) : value (f+g) V = value (low f+g) V := by
  refine le_antisymm (le_iInf fun x => ?_)
    (value_mono (fun x => add_le_add (low_le f x) le_rfl) V)
  change _ ≤ low f x + g x
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε ht
  have hn : g x ≠ ⊤ := by intro he; simp [he] at ht
  let r : ℝ≥0∞ := g x + ↑ε
  have hr : g x < r := ENNReal.lt_add_right hn (by exact_mod_cast hε.ne')
  let U : {W : Set X // IsOpen W ∧ x.val ∈ W} :=
    ⟨V ∩ g ⁻¹' Iio r,hv.inter (hg.isOpen_preimage r),x.property,hr⟩
  rw [add_assoc]
  refine le_trans (b := value f U.val + r) ?_
    (add_le_add (le_iSup (fun W : {W : Set X // IsOpen W ∧ x.val ∈ W} => value f W.val) U) le_rfl)
  unfold value
  rw [ENNReal.iInf_add]
  refine le_iInf fun y => ?_
  exact iInf_le_of_le ⟨y.val,y.property.1⟩
    (add_le_add le_rfl (show g y < r from y.property.2).le)

theorem replace_one (f g : X → ℝ≥0∞) (hf : UpperSemicontinuous f)
    (hg : UpperSemicontinuous g) {V : Set X} (hv : IsOpen V) :
    value (f+g) V = value (up (low f)+g) V := by
  refine le_antisymm ?_ (value_mono (fun x => add_le_add (up_low_le hf x) le_rfl) V)
  rw [one_side f g hg hv]
  exact value_mono (fun x => add_le_add (le_up (low f) x) le_rfl) V

theorem merged (f g : X → ℝ≥0∞) (hf : UpperSemicontinuous f)
    (hg : UpperSemicontinuous g) {V : Set X} (hv : IsOpen V) :
    value (f+g) V = value (low f+up (low g)) V ∧
    value (f+g) V = value (up (low f)+up (low g)) V := by
  have e : value (f+g) V = value (f+up (low g)) V := by
    rw [add_comm f g,replace_one g f hg hf hv,add_comm]
  exact ⟨e.trans (one_side _ _ (up_is _) hv),e.trans (replace_one _ _ hf (up_is _) hv)⟩

theorem composed (f g : X → ℝ≥0∞) (hf : UpperSemicontinuous f)
    (hg : UpperSemicontinuous g) :
    low (f+g) = low (up (low f)+up (low g)) := by
  funext x
  exact iSup_congr fun V => (merged f g hf hg V.property.1).2

def hide (f : X × Y → ℝ≥0∞) (x : X) := ⨅ y, f (x,y)
theorem hidden (f : X × Y → ℝ≥0∞) : low (hide f) = low (hide (low f)) := by
  funext x
  refine iSup_congr fun U => le_antisymm ?_
    (value_mono (fun z => iInf_mono fun y => low_le f (z,y)) U.val)
  refine le_iInf fun z => le_iInf fun y => ?_
  let W : {V : Set (X × Y) // IsOpen V ∧ (z.val,y) ∈ V} :=
    ⟨U.val ×ˢ univ,U.property.1.prod isOpen_univ,z.property,mem_univ _⟩
  refine le_iSup_of_le W (le_iInf fun p => ?_)
  exact iInf_le_of_le ⟨p.val.1,p.property.1⟩ (iInf_le _ p.val.2)

theorem composition (f g : X × Y → ℝ≥0∞)
    (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g) :
    value (f+g) univ = value (low f+up (low g)) univ ∧
    value (f+g) univ = value (up (low f)+up (low g)) univ ∧
    low (f+g) = low (up (low f)+up (low g)) ∧
    low (hide f) = low (hide (low f)) :=
  ⟨(merged f g hf hg isOpen_univ).1, (merged f g hf hg isOpen_univ).2,
    composed f g hf hg,hidden f⟩
end OSG.Values
