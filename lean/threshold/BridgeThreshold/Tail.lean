import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BridgeThreshold.Lens

namespace PHYS437.BridgeThreshold
open Real

theorem lens_ratio_large {q : ℝ} (hq : 1 ≤ q) :
    837 / 1000 * lens q 1 ≤ lens q (217/200) := by
  have hp : 0 < q := by linarith
  rw [lens_contact hp]
  unfold lens
  rw [ite_eq_left (show (217:ℝ)/200 < 1 + q by linarith)]
  field_simp
  have h1 : 0 ≤ q-1 := by linarith
  have h2 : 0 ≤ (q-1)^2 := sq_nonneg _
  have h3 : 0 ≤ (q-1)^3 := pow_nonneg h1 _
  nlinarith only [h1, h2, h3]

theorem exp_quadratic {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    exp (2*t) ≤ 1+2*t+3*t^2 := by
  have h := exp_bound' (x := 2*t) (by linarith) (by linarith) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem size_margin {q : ℝ} (hq : 1 ≤ q) :
    21/20 < 5 * exp (lens q (217/200)/5) / (4 + exp (2*(lens q 1/5))) := by
  let t := lens q 1/5
  have hp : 0 < q := by linarith
  have ht : 1/5 ≤ t ∧ t ≤ 1/2 := by
    unfold t
    rw [lens_contact hp]
    constructor <;> field_simp <;> linarith
  have hu := exp_quadratic (show 0 ≤ t by linarith [ht.1]) ht.2
  have hl : 1 + 837/1000*t ≤ exp (lens q (217/200)/5) := by
    unfold t
    linarith [lens_ratio_large hq, add_one_le_exp (lens q (217/200)/5)]
  apply (lt_div_iff₀ (by positivity : 0 < 4 + exp (2*(lens q 1/5)))).mpr
  change 21/20 * (4 + exp (2*t)) < _
  have hquad := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  nlinarith only [hu, hl, hquad, ht.1, ht.2]

theorem size_two_lens : lens (2 : ℝ) (217/200) = 207858313/128000000 := by
  norm_num [lens]

theorem size_two_margin :
    23/20 < 5 * exp (lens (2:ℝ) (217/200)/5) / (4 + exp (2*(lens (2:ℝ) 1/5))) := by
  rw [size_two_lens, lens_contact (by norm_num : (0:ℝ) < 2)]
  have hu := exp_bound' (x := 2*((1+3/(2*2))/5)) (by norm_num) (by norm_num) (n := 5) (by decide)
  have hl := exp_bound (x := (207858313/128000000)/5) (by norm_num) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at hl hu
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith

end PHYS437.BridgeThreshold
