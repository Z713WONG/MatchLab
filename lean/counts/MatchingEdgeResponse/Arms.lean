import MatchingEdgeResponse.Cavity
import MatchingEdgeResponse.Quadratic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse

theorem rescale (P : Params) {x y : ℝ} (h : Bounds P x y) (hy : 1 ≤ y) :
    ∃ d s : ℝ, 1 ≤ d ∧ 0 ≤ s ∧ s ≤ 1 ∧
      y = d*(1-s*P.u)/(1-P.u) ∧ x ≤ d*(1-s*P.v)/(1-P.v) := by
  have ha := sub_pos.mpr P.ult
  have hb := sub_pos.mpr P.hv
  have hu := P.hu
  have hv := P.vpos
  by_cases hc : y*(1-P.u) ≤ 1
  · refine ⟨1,(1-y*(1-P.u))/P.u,le_rfl,div_nonneg (sub_nonneg.mpr hc) hu.le,
      (div_le_one hu).mpr ?_,?_,h.affine.trans_eq ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right hy ha.le]
    · field_simp
      ring
    · unfold Params.k Params.S Params.q
      field_simp
      ring
  · refine ⟨y*(1-P.u),0,(le_of_not_ge hc),le_rfl,zero_le_one,?_,h.slope.trans_eq ?_⟩
    · field_simp
      ring
    · unfold Params.S
      field_simp
      ring

theorem scalar_bound (P : Params) {x y a b c d : ℝ} (hy : 0 < y) (hy' : y ≤ P.B)
    (hxy : P.q*y < x) (h1 : Bounds P a b) (h2 : Bounds P c d)
    (hb : 1 ≤ b) (hd : 1 ≤ d) :
    y/(y+b*d) - x/(x+a*c) < J P.B P.q := by
  obtain ⟨i,s,hi,hs,hs',hbi,hai⟩ := rescale P h1 hb
  obtain ⟨j,t,hj,ht,ht',hdj,hcj⟩ := rescale P h2 hd
  have hip := zero_lt_one.trans_le hi
  have hjp := zero_lt_one.trans_le hj
  have hp := P.Bpos
  have hq := P.qpos
  have hx := (mul_pos hq hy).trans hxy
  have ha := zero_lt_one.trans_le h1.lower
  have hc := zero_lt_one.trans_le h2.lower
  have hbu := sub_pos.mpr P.ult
  have hbv := sub_pos.mpr P.hv
  have hu := P.hu
  have hv := P.vpos
  let ω := y / (P.B * (i*j))
  have hw : 0 < ω := div_pos hy (by positivity)
  have hw' : ω ≤ 1 := (div_le_one (by positivity)).mpr
    (hy'.trans (le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le hi hj)))
  have eq : y = ω * P.B * (i*j) := by unfold ω; field_simp
  have yh : y / (y+b*d) = ω*P.v*(1-P.u)/den P.u P.v s t ω := by
    rw [eq,hbi,hdj]
    unfold Params.B den
    field_simp
  let A := i*(1-s*P.v)/(1-P.v)
  let C := j*(1-t*P.v)/(1-P.v)
  have hap : 0 < A := ha.trans_le hai
  have hcp : 0 < C := hc.trans_le hcj
  have hcmp : P.q*y/(P.q*y + A*C) < x/(x+a*c) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt := mul_lt_mul_of_pos_right hxy (mul_pos ha hc)
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul hai hcj hc.le hap.le) hx.le
    linarith only [hlt,hle]
  have xh : P.q*y/(P.q*y + A*C) = ω*P.u*(1-P.v)/den P.v P.u s t ω := by
    rw [eq]
    unfold Params.q Params.B den A C
    field_simp
  rw [xh] at hcmp
  rw [yh]
  exact lt_of_lt_of_le (sub_lt_sub_left hcmp _) (normalized_bound P hs hs' ht ht' hw.le hw')

end MatchingEdgeResponse
