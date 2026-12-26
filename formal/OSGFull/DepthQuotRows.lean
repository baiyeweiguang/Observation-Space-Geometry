import OSGFull.DepthTreeData
noncomputable section
open Matrix MvPolynomial OSG.DepthRing
namespace OSG.DepthTree
variable {B I J E L K : Type} [CommRing B]

inductive Row (E L K : Type)
  | unit (u : Slot E L K)
  | lin (u : Slot E L K) (i j : Fin 3)
  | ortho (u : Slot E L K) (i j : Fin 3)
  | axis (u : Slot E L K) (i : Fin 3)
  | orient (u : Slot E L K)
  | scale (l : Edge L K)
  | rot (l : Edge L K) (i j : Fin 3)
  | trans (l : Edge L K) (i : Fin 3)
  | camera (l : L) (i j : Fin 3)
  | center (l : L) (i : Fin 3)
  | track (k : K) (i : Fin 3)

def residual (N : Network I J E L K) (a : Data E L K B) : Row E L K → B
  | .unit u => sc (frame a u) * iv (frame a u) - 1
  | .lin u i j => lin (frame a u) i j - (sc (frame a u) • rot (frame a u)) i j
  | .ortho u i j => ((rot (frame a u))ᵀ * rot (frame a u)) i j -
      (1 : Mat3 B) i j
  | .axis u i => axis (frame a u) i - cross23 (rot (frame a u)) i
  | .orient u => (rot (frame a u) 0) ⬝ᵥ axis (frame a u) - 1
  | .scale l => sc (vertex a (N.dst l)) - sc (vertex a (N.src l)) * sc (link a l)
  | .rot l i j => rot (vertex a (N.dst l)) i j -
      (rot (vertex a (N.src l)) * rot (link a l)) i j
  | .trans l i => tr (vertex a (N.dst l)) i -
      act (vertex a (N.src l)) (tr (link a l)) i
  | .camera l i j => rot (link a (.inl l)) i j - (1 : Mat3 B) i j
  | .center l i => tr (link a (.inl l)) i - 0
  | .track k i => ray a (N.src (.inr k)) i -
      act (link a (.inr k)) (ray a (N.dst (.inr k))) i

theorem rows_iff (N : Network I J E L K) (a : Data E L K B) :
    (∀ i, residual N a i = 0) ↔ Valid N a := by
  constructor
  · intro h
    exact ⟨fun u => ⟨sub_eq_zero.mp (h (.unit u)),
      Matrix.ext fun i j => sub_eq_zero.mp (h (.lin u i j)),
      Matrix.ext fun i j => sub_eq_zero.mp (h (.ortho u i j)),
      funext fun i => sub_eq_zero.mp (h (.axis u i)),
      sub_eq_zero.mp (h (.orient u))⟩,
      fun l => ⟨sub_eq_zero.mp (h (.scale l)),
        Matrix.ext fun i j => sub_eq_zero.mp (h (.rot l i j)),
        funext fun i => sub_eq_zero.mp (h (.trans l i))⟩,
      fun l => ⟨Matrix.ext fun i j => sub_eq_zero.mp (h (.camera l i j)),
        funext fun i => sub_eq_zero.mp (h (.center l i))⟩,
      fun k => funext fun i => sub_eq_zero.mp (h (.track k i))⟩
  rintro ⟨hg,hc,hl,ht⟩ row
  cases row with
  | unit u => rw [residual,(hg u).1,sub_self]
  | lin u i j => rw [residual,(hg u).2.1,sub_self]
  | ortho u i j => rw [residual,(hg u).2.2.1,sub_self]
  | axis u i => rw [residual,(hg u).2.2.2.1,sub_self]
  | orient u => rw [residual,(hg u).2.2.2.2,sub_self]
  | scale l => rw [residual,(hc l).1,sub_self]
  | rot l i j => rw [residual,(hc l).2.1,sub_self]
  | trans l i => rw [residual,(hc l).2.2,sub_self]
  | camera l i j => rw [residual,(hl l).1,sub_self]
  | center l i => rw [residual,(hl l).2,Pi.zero_apply,sub_self]
  | track k i => rw [residual,ht k,sub_self]

end OSG.DepthTree
