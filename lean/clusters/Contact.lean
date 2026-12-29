import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace PHYS437.ShieldingAndClusters
noncomputable section

/-- Pointwise contact inclusion-exclusion, before integration. -/
theorem contact_cell (x y c : Bool) :
    (if (x || c) && y then (1:ℝ) else 0) - (if x && y then 1 else 0) =
    (if c && !x && y then 1 else 0) := by
  cases x <;> cases y <;> cases c <;> norm_num

/-- p is the uncrowded far occupancy, r the uncrowded near/far ratio of bound masses. -/
def near (p r : ℝ) := r*p / (1-p+r*p)

theorem near_of_odds (w r : ℝ) (hw : 0 < w) (hr : 0 < r) :
    near (w/(1+w)) r = r*w/(1+r*w) := by
  unfold near
  have h : 0 < 1-w/(1+w)+r*(w/(1+w)) := by
    have a : w/(1+w) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact add_pos (sub_pos.mpr a) (by positivity)
  rw [div_eq_div_iff h.ne' (by positivity)]
  field_simp
  ring

def signal (p r x y : ℝ) := near p r * x - p * y
def threshold (r x y : ℝ) := (y-r*x) / ((1-r)*y)

theorem contact_deriv (p r : ℝ) (N F : ℝ → ℝ) (x y : ℝ)
    (n : N 0 = 1) (f : F 0 = 1) (dn : HasDerivAt N x 0) (df : HasDerivAt F y 0) :
    HasDerivAt (fun t => Real.log (1 + near p r * (N t - 1)) -
      Real.log (1 + p * (F t - 1))) (signal p r x y) 0 := by
  have hn := (((dn.sub_const 1).const_mul (near p r)).const_add 1).log (by simp [n])
  have hf := (((df.sub_const 1).const_mul p).const_add 1).log (by simp [f])
  have H := hn.sub hf
  simp only [n, f, sub_self, mul_zero, add_zero, div_one] at H
  exact H

theorem finite_sign (p r x y : ℝ) (hx : 0 < 1+near p r*x) (hy : 0 < 1+p*y) :
    (0 < Real.log (1+near p r*x) - Real.log (1+p*y) ↔ 0 < signal p r x y) ∧
    (Real.log (1+near p r*x) - Real.log (1+p*y) < 0 ↔ signal p r x y < 0) := by
  simp only [signal, sub_pos, sub_neg, Real.log_lt_log_iff hx hy, Real.log_lt_log_iff hy hx,
    add_lt_add_iff_left]
  trivial

theorem exchange_sign (p r x y : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hr : 0 < r) (hr' : r < 1) (hy : 0 < y) :
    (0 < signal p r x y ↔ threshold r x y < p) ∧
    (signal p r x y < 0 ↔ p < threshold r x y) ∧
    (signal p r x y = 0 ↔ p = threshold r x y) := by
  have ht := mul_pos (sub_pos.mpr hr') hy
  have hd := add_pos (sub_pos.mpr hp') (mul_pos hr hp)
  have E : signal p r x y = (p*((1-r)*y)/(1-p+r*p))*(p-threshold r x y) := by
    unfold signal near threshold
    field_simp
    ring
  rw [E]
  have pos := div_pos (mul_pos hp ht) hd
  exact ⟨by rw [mul_pos_iff_of_pos_left pos, sub_pos],
    by simpa only [mul_zero, sub_neg] using (mul_lt_mul_iff_right₀ pos (b := p-threshold r x y) (c := 0)),
    by rw [mul_eq_zero, or_iff_right pos.ne', sub_eq_zero]⟩

def H3 (r x y m n : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < y ∧ 0 < n ∧
  r*x-y ∈ Set.Icc (-0.050728) (-0.050722) ∧
  r*(x-y) ∈ Set.Icc 0.117508 0.117514 ∧
  r*m-n ∈ Set.Icc (-0.0049533) (-0.0049527) ∧
  r*(m-n) ∈ Set.Icc 0.0359867 0.0359873

theorem H3_consistent : ∃ r x y m n, H3 r x y m n := by
  let y : ℝ := 0.168236 / (1-0.91089345)
  let n : ℝ := 0.040940 / (1-0.91089345)
  exact ⟨0.91089345,(y-0.050725)/0.91089345,y,(n-0.004953)/0.91089345,n,
    by norm_num [H3, Set.mem_Icc, y, n]⟩

theorem two_thresholds (r x y m n : ℝ) (h : H3 r x y m n) :
    threshold r x y ∈ Set.Ioo 0.30148 0.30154 ∧ threshold r m n ∈ Set.Ioo 0.12096 0.12100 := by
  obtain ⟨_,hr,hy,hn,⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,i⟩⟩ := h
  have hx := mul_pos (sub_pos.mpr hr) hy
  have hm := mul_pos (sub_pos.mpr hr) hn
  unfold threshold
  rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hx, div_lt_iff₀ hx, lt_div_iff₀ hm, div_lt_iff₀ hm]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem neighbour_band (u : ℝ) :
    (1 ≤ 2-2*u ∧ 1 ≤ 2+2*u) ↔ |u| ≤ 1/2 := by
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- Squared-distance tests for a core and two patches against an offset bead.
k is the squared length of the offset and t its dot product with the direction. -/
def allowed (k t : ℝ) : Prop :=
  1 ≤ k+1-2*t ∧ 0.5^2 < k+0.6^2-1.2*t ∧ 0.5^2 < k+1.4^2-2.8*t

theorem triplet_mask (u v z : ℝ) (unit : u^2 + v^2 + z^2 = 1) :
    (allowed 1 u ∧ allowed 1 (-u) ∧ allowed 4 (2*z) ∧ allowed 5 (u+2*z) ∧
       allowed 5 (-u+2*z) ∧ allowed 36 (6*z) ∧ allowed 37 (u+6*z) ∧
       allowed 37 (-u+6*z)) ↔ |u| ≤ 1/2 := by
  rw [abs_le]
  constructor
  · intro h
    constructor <;> linarith [h.1.1,h.2.1.1]
  intro h
  have hz : z ≤ 1 := by nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg (z-1)]
  have ha : u+2*z ≤ 2.25 := by
    nlinarith [sq_nonneg (u-0.45),sq_nonneg v,sq_nonneg (z-0.9)]
  have hb : -u+2*z ≤ 2.25 := by
    nlinarith [sq_nonneg (u+0.45),sq_nonneg v,sq_nonneg (z-0.9)]
  unfold allowed
  repeat' apply And.intro
  all_goals linarith only [h.1,h.2,hz,ha,hb]

theorem capture_survives (u v z : ℝ) (h : u^2 + v^2 + z^2 = 1)
    (hc : 4 + 1.4^2 - 5.6*z ≤ 0.685^2) : |u| ≤ 1/2 := by
  have hz : 0.98 ≤ z := by linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg v, sq_nonneg (z-0.98), sq_nonneg (u+1/2), sq_nonneg (u-1/2)]

def occupancy (f : ℝ) := (f/4)/(1+f/4)
theorem reference_change : occupancy 1 = 1/5 ∧ occupancy (1/2) = 1/9 := by norm_num [occupancy]

/-- f is the uncrowded far mass. D,C,F are the three crowded sector integrals. -/
def synergy (f D C F h : ℝ) :=
  let c := (1 - (4 + 1.4^2 - 0.685^2)/5.6)/2
  (1+(D+h*C)/4)*(1+f/4)/((1+(f-c+h*c)/4)*(1+F/4))

theorem printed_controls :
    let I := synergy 1 1.473653471 0.017667785 1.419067549
    let T := synergy (1/2) 0.738797533 0.017667785 0.709533774
    let P := synergy (1/2) 0.801601637 0.018649134 0.770265716
    let h := 5710.14673375
    I h < T h ∧ T h < P h ∧ T 1 < P 1 ∧ P 1 < I 1 := by norm_num [synergy]

end
end PHYS437.ShieldingAndClusters
