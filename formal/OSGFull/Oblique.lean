import OSGFull.Chord
import OSGFull.Rays
import ObsGeom.RayCharts
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique
structure Scene where
  n : V3
  m : V3
  P : V3
  Q : V3
  T : V3

def flip (s : Scene) : Scene := ⟨s.m,s.n,s.Q,s.P,-s.T⟩
def x (s : Scene) := s.n ⬝ᵥ s.T
def y (s : Scene) := s.m ⬝ᵥ s.T
def v (s : Scene) := (s.n ⨯₃ s.m) ⬝ᵥ s.T
def a (s : Scene) := s.n ⬝ᵥ s.Q
def b (s : Scene) := s.m ⬝ᵥ s.P
def c (s : Scene) := (s.n ⨯₃ s.m) ⬝ᵥ s.P
def e (s : Scene) := (s.n ⨯₃ s.m) ⬝ᵥ s.Q
def H (s : Scene) := area s.n s.m
def M (Y σ : ℝ) := 2*(Y+2/σ)^2
def r₀ (D : ℝ) := 1/(2*D)
def ordinary (s : Scene) (q : ℝ × ℝ) :=
  rcLoss q.1 q.2 (x s) (y s) (v s) (a s) (b s) (c s) (e s) / H s
def near (s : Scene) (q : ℝ × ℝ) :=
  rcSmall q.1 q.2 (x s) (y s) (v s) (a s) (b s) (c s) (e s) / (y s ^2 * H s)
def values (s : Scene) := {d | rayCost s.n s.m s.P s.Q s.T d}
def mainBox (D : ℝ) := Icc (r₀ D) 1 ×ˢ Icc 0 (2*D)
def smallBox (D : ℝ) := Icc 0 (r₀ D) ×ˢ Icc (-D) D
def active (s : Scene) (D : ℝ) := y s ≤ -(1/(4*D))
def charts (s : Scene) (D : ℝ) : Set ℝ := ordinary s '' mainBox D ∪
    {z | active s D ∧ z ∈ near s '' smallBox D}

structure Valid (s : Scene) (Y σ : ℝ) : Prop where
  hn : s.n ⬝ᵥ s.n = 1
  hm : s.m ⬝ᵥ s.m = 1
  hp : s.n ⬝ᵥ s.P = 1
  hq : s.m ⬝ᵥ s.Q = 1
  ht : s.T ⬝ᵥ s.T = 1
  hP : len (s.P - s.n) ≤ Y
  hQ : len (s.Q - s.m) ≤ Y
  pos : 0 < σ
  sep : σ^2 ≤ H s

variable {s : Scene} {Y σ D : ℝ}
theorem flip_order (s : Scene) :
    x (flip s) = -y s ∧ y (flip s) = -x s ∧ v (flip s) = v s ∧
    a (flip s) = b s ∧ b (flip s) = a s ∧ c (flip s) = -e s ∧ e (flip s) = -c s ∧
    H (flip s) = H s := by
  simp only [flip,x,y,v,a,b,c,e,H,area]
  rw [← cross_anticomm s.n s.m]
  simp only [dotProduct_neg,neg_dotProduct,neg_neg,and_self]

theorem Valid.swap (h : Valid s Y σ) : Valid (flip s) Y σ :=
  ⟨h.hm,h.hn,h.hq,h.hp,by simp [flip,dotProduct_neg,neg_dotProduct,h.ht],
   h.hQ,h.hP,h.pos,by rw [(flip_order s).2.2.2.2.2.2.2];exact h.sep⟩

theorem Valid.posH (h : Valid s Y σ) : 0 < H s := (pow_pos h.pos 2).trans_le h.sep

theorem sq_pos' (u : V3) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem len_sq (u : V3) : len u ^ 2 = u ⬝ᵥ u := Real.sq_sqrt (sq_pos' u)

theorem triangle (u w : V3) : len (u-w) ≤ len u + len w := by
  have hd : - (u ⬝ᵥ w) ≤ len u * len w := by
    simpa [len,neg_dotProduct,dotProduct_neg] using holder (-u) w
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w u]
  nlinarith [len_sq u,len_sq w]

theorem unit_bound (u w : V3) (hu : u ⬝ᵥ u = 1) : |u ⬝ᵥ w| ≤ len w := by
  have h := holder u w
  have g := holder (-u) w
  simp only [neg_dotProduct,dotProduct_neg,neg_neg,len,hu,Real.sqrt_one,one_mul] at h g
  exact abs_le.mpr ⟨by unfold len;linarith,h⟩

theorem scale_len (r : ℝ) (hr : 0 ≤ r) (u : V3) : len (r • u) = r * len u := by
  rw [len,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]
  rfl

theorem ray_bound (n P U : V3) (hn : n ⬝ᵥ n = 1) (hp : n ⬝ᵥ P = 1)
    (hu : n ⬝ᵥ U = 0) (hP : len (P-n) ≤ Y)
    (hU : U ⬝ᵥ U ≤ M Y σ+1)
    (hd : Real.sqrt (1+(Y+Real.sqrt (M Y σ+1))^2) ≤ D) : len (P+U) ≤ D := by
  have he : len (P+U-n) ≤ Y+Real.sqrt (M Y σ+1) := by
    have g := triangle (P-n) (-U)
    rw [show P-n- -U=P+U-n by abel,show len (-U)=len U by simp [len,neg_dotProduct,dotProduct_neg]] at g
    exact g.trans (add_le_add hP (Real.sqrt_le_sqrt hU))
  refine le_trans (Real.sqrt_le_sqrt ?_) hd
  have h := pow_le_pow_left₀ (show 0 ≤ len (P+U-n) from Real.sqrt_nonneg _) he 2
  rw [len_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (P+U) n,
    dotProduct_add n,hu,hp,hn] at h
  linarith

theorem ordinary_formula (h : Valid s Y σ) (r L : ℝ) (hr : 0 < r) :
    ordinary s (r,L) = numerator s.n s.m (L • s.T - r • s.P + s.Q) r / H s := by
  simp only [ordinary,rcLoss,numerator,x,y,v,a,b,c,e,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,h.hp,h.hq,mul_one]
  congr 1
  rw [show (L*(s.m ⬝ᵥ s.T)+1)/r-s.m ⬝ᵥ s.P =
    (L*(s.m ⬝ᵥ s.T)-r*(s.m ⬝ᵥ s.P)+1)/r by field_simp;ring,div_pow]

theorem physical (h : Valid s Y σ) {r L : ℝ} (hr : 0 < r) (hl : 0 < L) :
    ordinary s (r,L) ∈ values s := by
  rw [ordinary_formula h r L hr]
  exact (depth_profile _ _ _ _ _ h.hn h.hm h.posH _).mpr ⟨r,L,hr,hl,le_rfl⟩

theorem overlap (s : Scene) {r : ℝ} (hr : 0 < r) (hy : y s < 0) (t : ℝ) :
    near s (r,t) = ordinary s (r,(r*t-1)/y s) := by
  simp only [near,ordinary,← rc_chart hr hy]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hy.ne)
end OSG.Oblique
