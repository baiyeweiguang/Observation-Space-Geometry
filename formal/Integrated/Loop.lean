import Integrated.Rate

/-! Return an actual matrix/center scene to the next iteration.  The matrix of a
decoded frame is constructed from the images of three basis vectors.  The proof of
finite-run safety has no hypothesis about the output state or its objective. -/
namespace OSGProof.Scene
open Optics Matrix Filter
noncomputable section
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I]
variable (G : Scene I K O)

def delta (z : Z I K) (L : Route I) (x : Tri ℝ) :=
  G.frame z L x - G.frame z L 0

theorem delta_pair (h : G.orth) (z : Z I K) (L : Route I) (x y : Tri ℝ) :
    (G.delta z L x) ⬝ᵥ (G.delta z L y) = x ⬝ᵥ y := by
  have hx : energy (G.delta z L x) = energy x := by
    simpa only [delta,sub_zero] using G.frame_isometry h z L x 0
  have hy : energy (G.delta z L y) = energy y := by
    simpa only [delta,sub_zero] using G.frame_isometry h z L y 0
  have hd : energy (G.delta z L x-G.delta z L y) = energy (x-y) := by
    rw [delta,delta,sub_sub_sub_cancel_right,G.frame_isometry h]
  unfold energy at hx hy hd
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,sub_dotProduct,dotProduct_sub,
      dotProduct_sub,dotProduct_comm (G.delta z L y) (G.delta z L x),dotProduct_comm y x] at hd
  linarith

def axes (z : Z I K) (L : Route I) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => G.delta z L (Pi.single j 1) i)

theorem axes_transpose (h : G.orth) (z : Z I K) (L : Route I) (x : Tri ℝ) :
    (G.axes z L)ᵀ *ᵥ (G.delta z L x) = x := by
  funext i
  change (G.delta z L (Pi.single i 1)) ⬝ᵥ (G.delta z L x) = x i
  rw [G.delta_pair h]
  simp [dotProduct,Pi.single_apply]

theorem axes_orth (h : G.orth) (z : Z I K) (L : Route I) :
    (G.axes z L)ᵀ * G.axes z L = 1 := by
  ext i j
  change (G.delta z L (Pi.single i 1)) ⬝ᵥ (G.delta z L (Pi.single j 1)) = _
  rw [G.delta_pair h]
  simp [dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem axes_action (h : G.orth) (z : Z I K) (L : Route I) (x : Tri ℝ) :
    G.axes z L *ᵥ x = G.delta z L x := by
  have a := congrArg (fun u => G.axes z L *ᵥ u) (G.axes_transpose h z L x)
  have b := Matrix.mul_eq_one_comm.mp (G.axes_orth h z L)
  simpa only [mulVec_mulVec,b,one_mulVec] using a.symm

variable [DecidableEq K]
def assemble (T : Tree I) (z p : Z I K) : Scene I K O :=
  { G with rot := fun i => G.axes z (T i), center := fun i => G.unframe z (T i) 0,
           point := G.landmark T z p }

theorem assemble_frame (h : G.orth) (T : Tree I) (z p : Z I K) (i : Pose I) (x : Tri ℝ) :
    (G.assemble T z p).rot i *ᵥ (x-(G.assemble T z p).center i) = G.frame z (T i) x := by
  change G.axes z (T i) *ᵥ (x-G.unframe z (T i) 0) = _
  rw [mulVec_sub,G.axes_action h,G.axes_action h,delta,delta,G.frame_cancel h,
      sub_sub_sub_cancel_right,sub_zero]

theorem assemble_point (h : G.orth) (T : Tree I) (z p : Z I K) (o : O) :
    (G.assemble T z p).cameraPoint o = G.imagePoint T z p o :=
  G.assemble_frame h T z p (G.target o) (G.landmark T z p (G.track o))

theorem assemble_raw (h : G.orth) (T : Tree I) (z p : Z I K) :
    (G.assemble T z p).raw = G.projected T z p := by
  funext ob
  simp only [raw,G.assemble_point h]
  rfl


/-- Every point has an observation at the chosen anchor. -/
def covered : Prop := ∀ j, ∃ o, G.track o = j ∧ G.target o = G.anchor j

structure Ready (T : Tree I) : Prop where
  rot : G.orth
  depth : G.front
  paths : G.routes T
  cover : G.covered

variable [Fintype O]

def advance (T : Tree I) (n k : ℕ) (e : Bool) : Scene I K O :=
  let z := G.globalStep n k
  G.assemble T z (G.finish z e)

theorem closed_step {T : Tree I} (h : G.Ready T) (n k : ℕ) (e : Bool) :
    (G.advance T n k e).Ready T ∧ (G.advance T n k e).inputCost = G.value n k e ∧
    (G.advance T n k e).inputCost ≤ G.inputCost := by
  let z := G.globalStep n k
  let p := G.finish z e
  have H := G.world_result h.rot h.depth h.paths n k e
  have hv : ∀ o, 0 < (G.assemble T z p).cameraPoint o 2 := by
    intro o
    rw [G.assemble_point h.rot]
    exact H.1 o
  have ha : ∀ j, 0 < (G.assemble T z p).initial j 2 := by
    intro j
    obtain ⟨o,ht,he⟩ := h.cover j
    have hi : 0 < (G.assemble T z p).atCam (G.track o) (G.target o) 2 := hv o
    rw [ht,he] at hi
    exact hi
  have hw : (G.advance T n k e).raw = G.projected T z p := G.assemble_raw h.rot T z p
  refine ⟨⟨fun i => G.axes_orth h.rot z (T i),⟨ha,hv⟩,h.paths,h.cover⟩,?_⟩
  rw [inputCost,hw]
  exact H.2

theorem advance_strict {T : Tree I} (h : G.Ready T)
    (hr : ((G.model none).jac 0).regular) (hn : (G.model none).gradient 0 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k e, (G.advance T n k e).inputCost < G.inputCost := by
  filter_upwards [G.strict_from_input h.rot h.depth hr hn] with n hl
  intro k e
  exact lt_of_eq_of_lt (G.closed_step h n k e).2.1 (hl k e)

def run (T : Tree I) (n k : ℕ → ℕ) (e : ℕ → Bool) : ℕ → Scene I K O
  | 0 => G
  | i+1 => (run T n k e i).advance T (n i) (k i) (e i)

theorem run_ready {T : Tree I} (h : G.Ready T) (n k : ℕ → ℕ) (e : ℕ → Bool) (i : ℕ) :
    (G.run T n k e i).Ready T := by
  induction i with
  | zero => exact h
  | succ i ih => exact ((G.run T n k e i).closed_step ih (n i) (k i) (e i)).1

/-- Any sequence of budgets and point-finish flags returns a well-formed scene.
Even when rank is lost, guarded proposals do not increase the physical SSE. -/
theorem certifiedRun {T : Tree I} (h : G.Ready T) (n k : ℕ → ℕ) (e : ℕ → Bool) :
    (∀ i, (G.run T n k e i).Ready T) ∧
    (∀ i, (G.run T n k e (i+1)).inputCost = (G.run T n k e i).value (n i) (k i) (e i)) ∧
    Antitone (fun i => (G.run T n k e i).inputCost) := by
  have hr := G.run_ready h n k e
  refine ⟨hr,fun i => ((G.run T n k e i).closed_step (hr i) (n i) (k i) (e i)).2.1,?_⟩
  apply antitone_nat_of_succ_le
  intro i
  exact ((G.run T n k e i).closed_step (hr i) (n i) (k i) (e i)).2.2


omit [Fintype O] in
theorem assemble_links (h : G.orth) {T : Tree I} (z p : Z I K) (i : Pose I)
    (xs : List (Pose I × Bool)) (hw : routed T i xs) :
    G.linked (G.assemble T z p) z i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons b xs ih =>
    rw [linked]
    refine ⟨?_,ih b.1 (by rw [routed] at hw; exact hw.2)⟩
    intro X
    rw [G.assemble_frame h,G.assemble_frame h]
    exact (G.tree_leg h z T i b xs hw X).symm

theorem advance_recorded {T : Tree I} (h : G.Ready T) (n k : ℕ) (e : Bool) :
    G.recorded (G.advance T n k e) n k e := by
  let z := G.globalStep n k
  let p := G.finish z e
  change G.Decodes (G.assemble T z p) z p
  refine ⟨rfl,rfl,rfl,rfl,fun o => G.assemble_links h.rot z p _ _ (h.paths o),?_⟩
  intro j
  obtain ⟨o,ht,_⟩ := h.cover j
  have hv := (G.guarded_step (G.initialVisible h.rot h.depth) n k e).2.1
  have hr : 0 < (G.ray (G.track o)).2.val z := (hv (o,0)).2
  rw [ht] at hr
  unfold atCam
  rw [G.assemble_frame h.rot]
  change (G.ray j).2.val z • G.frame z (T (G.anchor j)) (G.landmark T z p j) = _
  rw [landmark,G.frame_cancel h.rot,smul_inv_smul₀ hr.ne']

open Topology
/-- Conditional rate for the actual recursive output. No decoder is assumed. -/
theorem run_rate {T : Tree I} (h : G.Ready T) (n k : ℕ → ℕ) (e : ℕ → Bool)
    (q eta m : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (he : 0 < eta) (he1 : eta ≤ 1)
    (hl : ∀ i, m ≤ (G.run T n k e i).inputCost)
    (hr : ∀ i, (((G.run T n k e i).model none).jac 0).regular)
    (hv : ∀ i, let M := (G.run T n k e i).model none; M.visible M.predict)
    (hb : ∀ i, let M := (G.run T n k e i).model none
               magnitude M.defect ≤ q*(magnitude (M.residual 0)-magnitude M.approx))
    (hg : ∀ i, let X := G.run T n k e i
               eta*(X.inputCost-m) ≤ energy (X.model none).motion) :
    (∀ i, (G.run T n k e i).inputCost-m ≤ (1-(1-q)*eta)^i*(G.inputCost-m)) ∧
    Tendsto (fun i => (G.run T n k e i).inputCost) atTop (𝓝 m) := by
  have hrdy := G.run_ready h n k e
  have H : Uniform (G.run T n k e) n k e q eta m :=
    ⟨hq,hq1,he,he1,hl,fun i => ⟨(hrdy i).rot,(hrdy i).depth⟩,
      fun i => (G.run T n k e i).advance_recorded (hrdy i) (n i) (k i) (e i),hr,hv,hb,hg⟩
  exact geometric_convergence H
end
end OSGProof.Scene
