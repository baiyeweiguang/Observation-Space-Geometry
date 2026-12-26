import OSGFull.AxialLocal
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial
variable (p A a t : ℝ) (hp : 0 < p) (hA : 0 < A) (ha : 1 < a) (hb : a < 2)
include hp hA ha hb

theorem optimum_zero : optimum p A a t 0 = a :=
  (local_box p A a t hp hA ha hb).1

theorem value_zero : value p A a t 0 = 0 := by
  simp [value,optimum_zero p A a t hp hA ha hb,loss]

theorem optimum_analytic : ContDiffAt ℝ ω (optimum p A a t) 0 := by
  have hi := (local_box p A a t hp hA ha hb).2.1
  exact hi.comp (f := fun s => (t,s)) 0 (by fun_prop)

theorem profile_analytic : ContDiffAt ℝ ω (profile p A a) (t,0) := by
  have hi := (local_box p A a t hp hA ha hb).2.1
  exact (surface_smooth p A a hp hb).contDiffAt.comp (t,0) (contDiffAt_id.prodMk hi)

theorem value_analytic : ContDiffAt ℝ ω (value p A a t) 0 :=
  (profile_analytic p A a t hp hA ha hb).comp (f := fun s => (t,s)) 0 (by fun_prop)

theorem value_deriv : HasDerivAt (value p A a t) (response p a t) 0 := by
  have hs := optimum_analytic p A a t hp hA ha hb
  have hu := (hs.differentiableAt (by simp)).hasDerivAt
  have hh : ContDiffAt ℝ ω (fun s => H p a t (optimum p A a t s)) 0 :=
    (H_smooth p a hp hb).contDiffAt.comp 0 (contDiffAt_const.prodMk hs)
  have he := (((hu.sub_const a).fun_pow 2).const_mul A).fun_add
    ((hasDerivAt_id (0:ℝ)).fun_mul (hh.differentiableAt (by simp)).hasDerivAt)
  simpa only [value,loss,optimum_zero p A a t hp hA ha hb,sub_self,
    show (2:ℕ)-1=1 by rfl,pow_one,mul_zero,zero_mul,zero_add,id_eq,
    one_mul,add_zero,H_response] using he

end OSG.Axial
