import Observable.Access
namespace Observable
noncomputable section
open Finset

theorem capacity_floor {s n b d : ℕ} (hd : 0<d) (hs : n≤s) (h : b*d≤s) :
    b≤n/d+(s-n) := by
  have h0 : s≤n+(s-n)*d := by
    have u := Nat.mul_le_mul_left (s-n) hd
    simp only [Nat.mul_one] at u
    omega
  have h1 : (b-(s-n))*d≤n := by
    rw [Nat.sub_mul]
    omega
  have h2 := (Nat.le_div_iff_mul_le hd).mpr h1
  omega

theorem connected_bound (n d s b r : ℕ) (hd : 0<d) (hs : n≤s)
    (h : b*d≤s) (hr : r+b=3*s) :
    6*n-n/d ≤ 3*n+r := by
  have t := capacity_floor hd hs h
  omega

theorem block_bound {I : Type*} (T : Finset I) (w : I → ℕ) (d n : ℕ)
    (hd : 0<d) (hw : ∀ i ∈ T,d≤w i) (hc : n≤∑ i ∈ T,w i) :
    6*n-n/d ≤ 3*n+∑ i ∈ T,(3*w i-1) := by
  have hs : T.card*d≤∑ i ∈ T,w i := by
    simpa using (sum_le_sum hw)
  apply connected_bound n d (∑ i ∈ T,w i) T.card _ hd hc hs
  rw [← show ∑ _i ∈ T,(1:ℕ)=T.card by simp,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have := hw i hi
  omega

def lowerDim (k m : ℕ) := 6*(k-1)-(k-1)/(m-1)

theorem sharp_petals {q d k r : ℕ} (h : r+q=3*(k-1))
    (hc : q=(k-1)/d) : 3*(k-1)+r=lowerDim k (d+1) := by
  unfold lowerDim
  rw [Nat.add_sub_cancel,← hc]
  omega

theorem eight_three : lowerDim 8 3=39 := by decide

theorem eight_pair : lowerDim 8 2=35 := by decide


end
end Observable
