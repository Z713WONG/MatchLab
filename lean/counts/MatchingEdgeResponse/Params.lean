import MatchingEdgeResponse.Admissible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse

def J (B q : ℝ) : ℝ :=
  B * (1-q) / Real.sqrt (1 + 2*B*(1+q) + B^2*(1-q)^2)

structure Params where
  u : ℝ
  v : ℝ
  hu : 0 < u
  huv : u < v
  hv : v < 1

namespace Params
variable (P : Params)

def B := P.v / ((1-P.u)*(1-P.v))
def q := P.u / P.v
def S := (1-P.u)/(1-P.v)
def k := P.S / P.q

theorem vpos : 0 < P.v := P.hu.trans P.huv
theorem ult : P.u < 1 := P.huv.trans P.hv
theorem Bpos : 0 < P.B := div_pos P.vpos (mul_pos (sub_pos.mpr P.ult) (sub_pos.mpr P.hv))
theorem qpos : 0 < P.q := div_pos P.hu P.vpos
theorem qlt : P.q < 1 := (div_lt_one P.vpos).mpr P.huv
theorem Slt : 1 < P.S := (one_lt_div (sub_pos.mpr P.hv)).mpr (sub_lt_sub_left P.huv 1)
theorem Spos : 0 < P.S := zero_lt_one.trans P.Slt
theorem kpos : 0 < P.k := div_pos P.Spos P.qpos
theorem p_lt : P.u * P.v < 1 := (mul_lt_of_lt_one_right P.hu P.hv).trans P.ult

theorem exists_of {b q₀ : ℝ} (hb : 0 < b) (hq : 0 < q₀) (hq' : q₀ < 1) :
    ∃ p : Params, p.B = b ∧ p.q = q₀ := by
  let f (x : ℝ) := b * ((1-q₀*x)*(1-x)) - x
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) zero_le_one
    hf.continuousOn (show 0 ∈ Set.Icc (f 1) (f 0) by simp [f,hb.le])
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 (by rintro rfl; simp [f,hb.ne'] at h)
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 (by rintro rfl; norm_num [f] at h)
  have hvq := mul_lt_of_lt_one_left hv0 hq'
  refine ⟨⟨q₀*v,v,mul_pos hq hv0,hvq,hv1⟩, ?_, ?_⟩
  · exact (div_eq_iff (mul_pos (sub_pos.mpr (hvq.trans hv1)) (sub_pos.mpr hv1)).ne').mpr
      (sub_eq_zero.mp h).symm
  · exact mul_div_cancel_right₀ _ hv0.ne'

theorem J_eq : J P.B P.q = (P.v-P.u)/(1-P.u*P.v) := by
  have hv := P.vpos
  have ha := sub_pos.mpr P.ult
  have hb := sub_pos.mpr P.hv
  have hc := sub_pos.mpr P.p_lt
  have hr : 1 + 2 * P.B * (1 + P.q) + P.B^2 * (1-P.q)^2 =
      ((1-P.u*P.v)/((1-P.u)*(1-P.v)))^2 := by
    unfold B q
    field_simp
    ring
  rw [J, hr, Real.sqrt_sq (by positivity)]
  unfold B q
  field_simp

theorem cavity_scalar {x : ℝ} (hx : 1 ≤ x) :
    1/x - P.S*P.q / (1 + P.k*(x-1)) ≤ (P.S-1)/P.B := by
  have h1 := P.Bpos
  have h2 := P.kpos
  have h3 : 0 < x := by linarith
  have h4 : 0 < 1 + P.k*(x-1) := by
    have hx' := sub_nonneg.mpr hx
    positivity
  have ha := sub_pos.mpr P.ult
  have hb := sub_pos.mpr P.hv
  have hu := P.hu
  have hv := P.vpos
  have hd := sub_pos.mpr P.huv
  have id : (P.S-1)*x*(1+P.k*(x-1)) + P.S*P.q*P.B*x - P.B*(1+P.k*(x-1)) =
      P.v*(P.v-P.u)/(P.u*(1-P.u)*(1-P.v)^2) * (1-(1-P.u)*x)^2 := by
    unfold k S q B
    field_simp
    ring
  have h : 0 ≤ (P.S-1)*x*(1+P.k*(x-1)) + P.S*P.q*P.B*x - P.B*(1+P.k*(x-1)) := by
    rw [id]
    positivity
  field_simp
  linarith only [h]

end Params
end MatchingEdgeResponse
