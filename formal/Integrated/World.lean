import Integrated.Rigid

/-! Constructive decoder. Routes are lists of forward tree edges from a common root.
A backward observation segment cancels the last forward leg. No pose solution or
cost-preservation equality is supplied to the main theorem. -/
namespace OSGProof.Scene
noncomputable section
open Matrix Optics Filter
variable {I K O : Type}
abbrev Route (I : Type) := List (Pose I × Pose I)
abbrev Tree (I : Type) := Pose I → Route I
def routed (T : Tree I) (i : Pose I) : List (Pose I × Bool) → Prop
  | [] => True
  | (j,back)::xs => (if back then T i = T j ++ [(j,i)] else T j = T i ++ [(i,j)]) ∧
                    routed T j xs

def routes (G : Scene I K O) (T : Tree I) :=
  ∀ o, routed T (G.anchor (G.track o)) (G.path o)

variable [Fintype I] [Fintype K] [DecidableEq I] (G : Scene I K O)
def frame (z : Z I K) : Route I → Tri ℝ → Tri ℝ
  | [],x => x
  | e::es,x => frame z es (G.F z e.1 e.2 x)
def unframe (z : Z I K) : Route I → Tri ℝ → Tri ℝ
  | [],x => x
  | e::es,x => G.Bwd z e.1 e.2 (unframe z es x)

theorem frame_cancel (ho : G.orth) (z : Z I K) (L : Route I) (x : Tri ℝ) :
    G.frame z L (G.unframe z L x) = x := by
  induction L with
  | nil => rfl
  | cons e es ih => rw [unframe,frame,redo _ ho,ih]

theorem frame_isometry (ho : G.orth) (z : Z I K) (L : Route I) (x y : Tri ℝ) :
    energy (G.frame z L x-G.frame z L y) = energy (x-y) := by
  induction L generalizing x y with
  | nil => rfl
  | cons e es ih => rw [frame,frame,ih,leg_isometry _ ho]

theorem frame_snoc (z : Z I K) (L : Route I) (i j : Pose I) (x : Tri ℝ) :
    G.frame z (L++[(i,j)]) x = G.F z i j (G.frame z L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,frame,ih]

theorem tree_leg (ho : G.orth) (z : Z I K) (T : Tree I) (i : Pose I)
    (e : Pose I × Bool) (es : List (Pose I × Bool)) (h : routed T i (e::es)) (x : Tri ℝ) :
    G.leg z i e (G.frame z (T i) x) = G.frame z (T e.1) x := by
  rcases e with ⟨j,b⟩
  cases b
  · have hh : T j = T i ++ [(i,j)] := h.1
    change G.F z i j _ = G.frame z (T j) _
    rw [hh,frame_snoc]
  · have hh : T i = T j ++ [(j,i)] := h.1
    change G.Bwd z j i (G.frame z (T i) x) = G.frame z (T j) x
    rw [hh,frame_snoc,undo _ ho]

theorem tree_walk (ho : G.orth) (T : Tree I) (z p : Z I K)
    (i : Pose I) (xs : List (Pose I × Bool)) (hr : routed T i xs) (x : Tri ℝ)
    (q : Tri (Scene.T I K)) (r : Scene.T I K)
    (hq : readV q p = r.val p • G.frame z (T i) x) :
    readV (xs.foldl (fun s e => G.travel (some z) s e r) (i,q)).2 p =
    r.val p • G.frame z (T (last i xs)) x := by
  induction xs generalizing i q with
  | nil => exact hq
  | cons e es ih =>
    rw [List.foldl_cons,last]
    apply ih e.1 hr.2 (G.travel (some z) (i,q) e r).2
    rw [G.leg_scale z p i e q r _ hq,G.tree_leg ho z T i e es hr x]

variable [DecidableEq K]
def landmark (T : Tree I) (z p : Z I K) (k : K) :=
  G.unframe z (T (G.anchor k)) (((G.ray k).2.val z)⁻¹ •
    (readV (G.ray k).1 z + readV (dp k) p))
def imagePoint (T : Tree I) (z p : Z I K) (o : O) :=
  G.frame z (T (G.target o)) (G.landmark T z p (G.track o))
def projected (T : Tree I) (z p : Z I K) (ob : O × Fin 3) :=
  let q := G.imagePoint T z p ob.1
  (if ob.2 = 2 then q 0-G.baseline else q ob.2)/q 2-G.obs ob.1 ob.2

theorem realize (ho : G.orth) {T : Tree I} (ht : G.routes T) (z p : Z I K)
    (hv : (G.model (some z)).visible p) (o : O) :
    readV (G.observe (some z) o).1 p =
      (G.observe (some z) o).2.val p • G.imagePoint T z p o := by
  have hr : 0 < (G.ray (G.track o)).2.val z := (hv (o,0)).2
  apply G.tree_walk ho T z p _ _ (ht o) (G.landmark T z p (G.track o))
    (fun l => Term.lit (((G.ray (G.track o)).1 l).val z) + dp (G.track o) l)
    (hold (some z) (G.ray (G.track o)).2)
  unfold landmark
  rw [G.frame_cancel ho]
  change _ = (G.ray (G.track o)).2.val z • _
  rw [smul_inv_smul₀ hr.ne']
  rfl

theorem reproject (ho : G.orth) {T : Tree I} (ht : G.routes T) (z p : Z I K)
    (hv : (G.model (some z)).visible p) :
    (∀ o, 0 < G.imagePoint T z p o 2) ∧ (G.model (some z)).residual p = G.projected T z p := by
  constructor
  · intro o
    have hp : 0 < readV (G.observe (some z) o).1 p 2 := (hv (o,0)).1
    rw [G.realize ho ht z p hv o,Pi.smul_apply,smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp (le_of_lt (hv (o,0)).2)
  · funext ob
    have hr : 0 < (G.observe (some z) ob.1).2.val p := (hv ob).2
    have eq (l : Fin 3) : ((G.observe (some z) ob.1).1 l).val p =
        (G.observe (some z) ob.1).2.val p * G.imagePoint T z p ob.1 l :=
      congrFun (G.realize ho ht z p hv ob.1) l
    simp only [Model.residual,Row.residual,model,projected]
    split
    · rw [sub_val,mul_val,lit_val,eq,eq,mul_comm G.baseline,← mul_sub,
        mul_div_mul_left _ _ hr.ne']
    · rw [eq,eq,mul_div_mul_left _ _ hr.ne']

variable [Fintype O]
theorem world_result (ho : G.orth) (hf : G.front) {T : Tree I} (ht : G.routes T)
    (n k : ℕ) (e : Bool) :
    let z := G.globalStep n k
    let p := G.finish z e
    (∀ o, 0 < G.imagePoint T z p o 2) ∧ energy (G.projected T z p) = G.value n k e ∧
    energy (G.projected T z p) ≤ energy G.raw := by
  obtain ⟨_,hv,h1,h2⟩ := G.guarded_step (G.initialVisible ho hf) n k e
  have H := G.reproject ho ht _ _ hv
  have hx := congrArg energy H.2.symm
  exact ⟨H.1,hx,hx.le.trans (h1.trans (h2.trans_eq (G.cost_at_base ho hf)))⟩

theorem world_strict (ho : G.orth) (hf : G.front) {T : Tree I} (ht : G.routes T)
    (hr : ((G.model none).jac 0).regular) (hn : (G.model none).gradient 0 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k e, let z := G.globalStep n k; energy (G.projected T z (G.finish z e)) < energy G.raw := by
  filter_upwards [G.strict_from_input ho hf hr hn] with n h
  intro k e
  exact lt_of_eq_of_lt (G.world_result ho hf ht n k e).2.1 (h k e)

end
end OSGProof.Scene
