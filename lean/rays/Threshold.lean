import Rays
noncomputable section
namespace PHYS437.EarlyPhases
open Set

def excess (u v : ℝ) : ℝ := 1 - (u+v) - (8 + 3*(u+v))*(u*v) - (u*v)^2

def Threshold (q : ℝ) : Prop :=
  q ∈ Ioo (0:ℝ) 1 ∧ ∃ v ∈ Ioo (0:ℝ) 1,
    (1-q*v)*(1-v) = v ∧ excess (q*v) v / ((1+q*v+v+q*v*v)*(1-q*v*v)) = 0

def poly (z : ℝ) : ℝ := 1 - 20*z - 12*z^2 + 36*z^3 - 5*z^4
def param (z : ℝ) : ℝ := 4*z/(1-z^2)

theorem poly_id {z : ℝ} (hz : 0 ≤ z) :
    2*(1+z)^2 * excess (2*z/(1+z)) ((1-z)/2) = poly z := by
  have hp : 0 < 1+z := by linarith
  unfold poly excess
  field_simp
  ring

theorem poly_dec : StrictAntiOn poly (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy h
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have ha : x^2 ≤ 1/16 := by nlinarith
  have hb : y^2 ≤ 1/16 := by nlinarith
  have hc : x*y ≤ 1/16 := by nlinarith [sq_nonneg (x-y)]
  have hd : 0 ≤ (x+y)*(x^2+y^2) :=
    mul_nonneg (add_nonneg hx hy) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hp : 0 < 20 + 12*(x+y) - 36*(x^2+x*y+y^2) + 5*(x+y)*(x^2+y^2) := by linarith
  unfold poly
  linarith only [mul_pos (sub_pos.mpr h) hp]

theorem param_inc : StrictMonoOn param (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy h
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have ha : 0 < 1-x^2 := by nlinarith
  have hb : 0 < 1-y^2 := by nlinarith
  unfold param
  rw [div_lt_div_iff₀ ha hb]
  linarith only [mul_pos (sub_pos.mpr h) (show 0 < 1+x*y by
    linarith [mul_nonneg hx hy])]

theorem threshold_reduce {q : ℝ} (h : Threshold q) :
    ∃ z ∈ Icc (0:ℝ) (1/4), poly z = 0 ∧ q = param z := by
  obtain ⟨⟨hq,hq'⟩,v,⟨hv,hv'⟩,he,hr⟩ := h
  let z := 1-2*v
  have hz : 0 < z := by
    unfold z
    linarith only [he,mul_pos (mul_pos hq hv) (sub_pos.mpr hv')]
  have hz' : z < 1 := by unfold z; linarith
  have ha : q * (1-z^2) = 4*z := by unfold z; linarith only [he]
  have hp : 0 < 1-z^2 := by nlinarith
  have hb : z ≤ 1/4 := by linarith [mul_lt_mul_of_pos_right hq' hp,sq_nonneg z]
  have hu : 2*z/(1+z) = q*v := by
    rw [div_eq_iff (show 1+z ≠ 0 by linarith)]
    unfold z
    linarith only [he]
  have hd : 0 < 1-q*v*v := by
    linarith [mul_lt_mul_of_pos_right hq' (sq_pos_of_pos hv),mul_lt_mul_of_pos_right hv' hv]
  have hd' : 0 < 1+q*v+v+q*v*v := by
    linarith [mul_pos hq hv,mul_pos (mul_pos hq hv) hv]
  have hn := (div_eq_zero_iff.mp hr).resolve_right (mul_pos hd' hd).ne'
  refine ⟨z,⟨hz.le,hb⟩,?_,(eq_div_iff hp.ne').mpr ha⟩
  rw [← poly_id hz.le,hu,show (1-z)/2 = v by unfold z; ring,hn,mul_zero]

theorem threshold_lift {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/4)) (h : poly z = 0)
    (h1 : param z < 1) : Threshold (param z) := by
  obtain ⟨hz,hz'⟩ := hz
  have hp : 0 < 1-z^2 := by nlinarith
  have hd : 0 < 1+z := by linarith
  have ha : param z * ((1-z)/2) = 2*z/(1+z) := by
    unfold param
    field_simp
    ring
  refine ⟨⟨div_pos (by linarith) hp,h1⟩,(1-z)/2,⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [ha]
    field_simp
    ring
  · rw [ha]
    apply div_eq_zero_iff.mpr
    left
    rw [← poly_id hz.le] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_pos (by norm_num) (pow_pos hd 2)).ne'

theorem threshold_unique :
    ∃ q : ℝ, Threshold q ∧ q ∈ Ioo (1955847000365/10000000000000:ℝ)
      (1955847000367/10000000000000) ∧ ∀ p : ℝ, Threshold p → p = q := by
  let a : ℝ := 4877982794864/100000000000000
  let b : ℝ := 4877982794865/100000000000000
  have ha : a ∈ Icc (0:ℝ) (1/4) := by norm_num [a]
  have hb : b ∈ Icc (0:ℝ) (1/4) := by norm_num [b]
  have hc : ContinuousOn poly (Icc a b) := by
    unfold poly
    fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (show a ≤ b by norm_num [a,b]) hc
    (show (0:ℝ) ∈ Icc (poly b) (poly a) by norm_num [a,b,poly])
  have hi : z ∈ Ioo (0:ℝ) (1/4) :=
    ⟨lt_of_lt_of_le (by norm_num [a]) hz.1,lt_of_le_of_lt hz.2 (by norm_num [b])⟩
  have hj : z ∈ Icc (0:ℝ) (1/4) := ⟨hi.1.le,hi.2.le⟩
  have hl : 1955847000365/10000000000000 < param z :=
    lt_of_lt_of_le (by norm_num [a,param]) (param_inc.monotoneOn ha hj hz.1)
  have hu : param z < 1955847000367/10000000000000 :=
    lt_of_le_of_lt (param_inc.monotoneOn hj hb hz.2) (by norm_num [b,param])
  refine ⟨param z,threshold_lift hi he (by linarith),⟨hl,hu⟩,?_⟩
  intro p hp
  obtain ⟨w,hw,he',rfl⟩ := threshold_reduce hp
  rw [poly_dec.injOn hw hj (he'.trans he.symm)]

end PHYS437.EarlyPhases
