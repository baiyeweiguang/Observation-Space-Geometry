import Mathlib.Topology.Instances.ENNReal.Lemmas
import OSGFull.Contact
open Set Filter ObsGeom OSG.Values
open scoped Topology ENNReal
noncomputable section
namespace OSG.Contact
variable {S U : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {X Y : Type}

open Classical in
def charge (A : Region S X) (s : S) (x : X) :=
  if s ∈ A.legal x then ENNReal.ofReal (A.cost x s) else ⊤

def profile (A : Region S X) (s : S) := ⨅ x, charge A s x

def joinCost (A : Region S X) (B : Region S Y) (s : S) :=
  ⨅ x, ⨅ y, charge A s x + charge B s y

theorem profile_usc (A : Region S X) : UpperSemicontinuous (profile A) := by
  classical
  intro s b hs
  obtain ⟨x,hx⟩ := iInf_lt_iff.mp (show (⨅ x, charge A s x) < b from hs)
  have hl : s ∈ A.legal x := by by_contra h; simp [charge,h] at hx
  rw [charge,if_pos hl] at hx
  have hc := ENNReal.continuous_ofReal.continuousAt.comp (f := A.cost x) (A.regular x s hl).continuousAt
  filter_upwards [(A.openDomain x).mem_nhds hl,hc.eventually (gt_mem_nhds hx)] with t ht hu
  apply lt_of_le_of_lt (iInf_le (charge A t) x)
  simpa [charge,ht] using hu

theorem join_profile (A : Region S X) (B : Region S Y) :
    joinCost A B = profile A + profile B := by
  funext s
  simp only [Pi.add_apply,profile,joinCost,ENNReal.iInf_add]
  refine iInf_congr fun x => ?_
  rw [add_comm,ENNReal.iInf_add]
  exact iInf_congr fun _ => add_comm _ _

theorem merged_values (A : Region S X) (B : Region S Y) :
    value (joinCost A B) univ = value (low (profile A)+up (low (profile B))) univ ∧
    value (joinCost A B) univ = value (up (low (profile A))+up (low (profile B))) univ ∧
    low (joinCost A B) = low (up (low (profile A))+up (low (profile B))) := by
  rw [join_profile]
  have h := merged _ _ (profile_usc A) (profile_usc B) isOpen_univ
  exact ⟨h.1,h.2,composed _ _ (profile_usc A) (profile_usc B)⟩

theorem hidden_value (A : Region (S × U) X) :
    low (fun s => ⨅ u : U, ⨅ x : X, charge A (s,u) x) =
      low (fun s => ⨅ u : U, low (profile A) (s,u)) :=
  Values.hidden (profile A)
end OSG.Contact
