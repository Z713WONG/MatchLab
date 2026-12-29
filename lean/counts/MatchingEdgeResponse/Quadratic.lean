import MatchingEdgeResponse.Params

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse

def quadratic (u v s t ω : ℝ) :=
  (1-s*u)*(1-s*v)*(1-t*u)*(1-t*v) -
    ω*(1+u*v-(s+t)*(u+v)+s*t*(u^2+u*v+v^2-u^2*v^2)) + ω^2*u*v

private theorem constant_nonneg {p s t ω : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hw' : ω ≤ 1) :
    0 ≤ p*(ω-(1-s)*(1-t))^2 + (1-s)*(1-t)*(1-p)*(1-ω-s*t*p) := by
  have h1 := sub_nonneg.mpr hs'
  have h2 := sub_nonneg.mpr ht'
  have h3 := sub_nonneg.mpr hp'
  have h4 := sub_nonneg.mpr hw'
  by_cases h : 0 ≤ 1-ω-s*t*p
  · positivity
  let g := Real.sqrt (s*t)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g^2 = s*t := Real.sq_sqrt (by positivity)
  have hg1 : g ≤ 1 := by
    have := mul_le_of_le_one_left ht hs'
    nlinarith
  have hsum : 2*g ≤ s+t := by
    by_contra! hlt
    have := mul_self_lt_mul_self (by positivity : 0 ≤ s+t) hlt
    nlinarith [sq_nonneg (s-t)]
  have hm : (1-s)*(1-t) ≤ (1-g)^2 := by nlinarith
  have hdiff : g*(1-g) ≤ ω-(1-s)*(1-t) := by
    have gp := mul_le_of_le_one_right (mul_nonneg hs ht) hp'
    nlinarith [mul_le_of_le_one_right hg hg1]
  have hsq := mul_self_le_mul_self (mul_nonneg hg (sub_nonneg.mpr hg1)) hdiff
  have he := mul_le_mul_of_nonneg_left hsq hp
  have hc : (1-s)*(1-t)*(1-p)*(s*t*p-(1-ω)) ≤ (1-g)^2 * 1 * (g^2*p) := by
    apply mul_le_mul _ _ (by linarith) (by positivity)
    · exact mul_le_mul hm (by linarith) h3 (sq_nonneg _)
    · rw [hg2]
      linarith
  linarith only [he,hc]

set_option maxHeartbeats 800000 in
theorem quadratic_nonneg (P : Params) {s t ω : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : 0 ≤ ω) (hw' : ω ≤ 1) :
    0 ≤ quadratic P.u P.v s t ω := by
  let p := P.u*P.v
  let δ := (1-P.u)*(1-P.v)
  have hp : 0 ≤ p := (mul_pos P.hu P.vpos).le
  have hp' : p ≤ 1 := P.p_lt.le
  have hd : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr P.ult.le) (sub_nonneg.mpr P.hv.le)
  have h0 := constant_nonneg hp hp' hs hs' ht ht' hw'
  have h1 := sub_nonneg.mpr hs'
  have h2 := sub_nonneg.mpr ht'
  have h3 := sub_nonneg.mpr hw'
  have h4 := sub_nonneg.mpr ((mul_le_of_le_one_left hp hs').trans hp')
  have h5 := sub_nonneg.mpr ((mul_le_of_le_one_left hp ht').trans hp')
  have id : quadratic P.u P.v s t ω =
      (p*(ω-(1-s)*(1-t))^2 + (1-s)*(1-t)*(1-p)*(1-ω-s*t*p)) +
      ((1-ω)*(s*(1-t)*(1-t*p)+t*(1-s)*(1-s*p))+ω*s*t*p*(s+t))*δ +
      s*t*(1-ω)*δ^2 := by
    unfold quadratic p δ
    ring
  rw [id]
  exact add_nonneg (add_nonneg h0 (by positivity)) (by positivity)

def den (u v s t ω : ℝ) := ω*v*(1-u) + (1-v)*(1-s*u)*(1-t*u)

theorem den_pos {u v s t ω : ℝ} (hu : 0 < u) (hu' : u < 1) (hv : 0 < v)
    (hv' : v < 1) (hs : s ≤ 1) (ht : t ≤ 1) (hw : 0 ≤ ω) : 0 < den u v s t ω := by
  have h1 := sub_pos.mpr hu'
  have h2 := sub_pos.mpr hv'
  have h3 := sub_pos.mpr ((mul_le_of_le_one_left hu.le hs).trans_lt hu')
  have h4 := sub_pos.mpr ((mul_le_of_le_one_left hu.le ht).trans_lt hu')
  unfold den
  positivity

set_option maxHeartbeats 1500000 in
theorem normalized_bound (P : Params) {s t ω : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : 0 ≤ ω) (hw' : ω ≤ 1) :
    ω*P.v*(1-P.u) / den P.u P.v s t ω - ω*P.u*(1-P.v) / den P.v P.u s t ω ≤ J P.B P.q := by
  have hq := quadratic_nonneg P hs hs' ht ht' hw hw'
  have h1 := den_pos P.hu P.ult P.vpos P.hv hs' ht' hw
  have h2 := den_pos P.vpos P.hv P.hu P.ult hs' ht' hw
  have h3 := sub_pos.mpr P.p_lt
  have h4 := sub_pos.mpr P.ult
  have h5 := sub_pos.mpr P.hv
  have h6 := sub_pos.mpr P.huv
  have key : (P.v-P.u)*den P.u P.v s t ω*den P.v P.u s t ω -
      (ω*P.v*(1-P.u)*den P.v P.u s t ω - ω*P.u*(1-P.v)*den P.u P.v s t ω)*(1-P.u*P.v)
      = (P.v-P.u)*(1-P.u)*(1-P.v)*quadratic P.u P.v s t ω := by
    unfold quadratic den
    ring
  have hk := (show 0 ≤ (P.v-P.u)*(1-P.u)*(1-P.v)*quadratic P.u P.v s t ω by positivity)
  rw [← key] at hk
  rw [P.J_eq, div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) h3]
  linarith only [hk]

end MatchingEdgeResponse
