import OSGFull.TrainTable
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def middle (hk : 0 < k) : Fin k := ⟨k/2,by omega⟩

abbrev Packet (k : ℕ) (J : Type) := Fin (k/2) → J

variable [Nonempty J]

def read (i : Fin k) (p : Packet k J) : J :=
  if h : i.val < k/2 then p ⟨i.val,h⟩ else
  if h : k/2 < i.val then p ⟨k - 1 - i.val,by omega⟩ else Classical.arbitrary J

def which (e : Fin k ≃ I) (l r : Packet k J) (i : I) : J :=
  read (e.symm i) (if (e.symm i).val < k/2 then l else r)

theorem dispatch (e : Fin k ≃ I) (hk : 0 < k) (a : I → J) :
    ∃ l r : Packet k J, ∀ i, i ≠ e (middle hk) → which e l r i = a i := by
  let l : Packet k J := fun j => a (e ⟨j.val,by omega⟩)
  let r : Packet k J := fun j => a (e ⟨k-1-j.val,by omega⟩)
  refine ⟨l,r,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := e.surjective i
  have hm : j.val ≠ k/2 := fun h => hi (congrArg e (Fin.ext h))
  rw [which,e.symm_apply_apply,read]
  by_cases h : j.val < k/2
  · rw [dif_pos h,if_pos h]
  · rw [dif_neg h,dif_pos (show k/2 < j.val by omega),if_neg h]
    unfold r
    apply congrArg a
    apply congrArg e
    exact Fin.ext (by dsimp; omega)

def site (e : Fin k ≃ I) (f : I → J → Camera → ℝ) (i : I) (p : Packet k J) :=
  f i (read (e.symm i) p)

variable [Fintype I] [DecidableEq I]

def others (e : Fin k ≃ I) (hk : 0 < k) := Finset.univ.erase (e (middle hk))

def center (K : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I) (hk : 0 < k)
    (f : I → J → Camera → ℝ) (l r : Packet k J) (x : Camera) :=
  offset K S (others e hk) f (which e l r) (fun _ => x)

theorem aligned (K : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I) (hk : 0 < k)
    (f : I → J → Camera → ℝ) (x : Pose I) (l r : Packet k J) :
    score (middle hk) e (site e f) (center K S e hk f) x l r =
      ledger (others e hk) f (which e l r) x + offset K S (others e hk) f (which e l r) x := by
  let m := middle hk
  have he : center K S e hk f l r (x (e m)) =
      offset K S (others e hk) f (which e l r) x := by
    apply offset_eq (fun _ _ => rfl)
    intro i hi
    have : i = e m := by simpa [others,m] using hi
    rw [this]
  rw [score,he,add_comm]
  congr 1
  let u := fun i => f i (which e l r i) (x i)
  have hh : ∑ i ∈ Finset.univ.erase m, u (e i) = ∑ i ∈ others e hk, u i := by
    apply add_left_cancel (a := u (e m))
    unfold others
    rw [Finset.add_sum_erase _ u (Finset.mem_univ (e m)),
      ← Equiv.sum_comp e u,Finset.add_sum_erase _ (fun j => u (e j)) (Finset.mem_univ m)]
  apply Eq.trans _ hh
  apply Finset.sum_congr rfl
  intro i _
  simp only [u,site,which,Equiv.symm_apply_apply,middle]

theorem Dictionary.model [Fintype J] {K : Pose I → ℝ} {S : Boxes I}
    {f : I → J → Camera → ℝ} {ε : ℝ} (h : Dictionary K S f ε) (hs : Windows S)
    (hc : ContinuousOn K (box S)) (e : Fin k ≃ I) (hk : 0 < k) :
    Model K S e (Packet k J) 0 ε := by
  apply realize S hs K (middle hk) e (site e f) (center K S e hk f)
    (fun i j => h.1 i _) ε
  intro x hx
  simp only [aligned]
  refine ⟨fun l r => h.lower hs hc hx,?_⟩
  obtain ⟨a,ha⟩ := h.hit (others e hk) hx
  obtain ⟨l,r,hr⟩ := dispatch e hk a
  have he : ∀ i ∈ others e hk, which e l r i = a i :=
    fun i hi => hr i (Finset.mem_erase.mp hi).1
  refine ⟨l,r,?_⟩
  rw [ledger_eq (x := x) he (fun _ _ => rfl),offset_eq (x := x) he (fun _ _ => rfl)]
  exact ha

end OSG.Train
