import BridgeThreshold.Capture
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real

theorem contact_substitution (F : ℝ → ℝ) :
    (∫ x in Icc (-1 : ℝ) (1/2), F x ∂orient) =
    (∫ d in Icc (1 : ℝ) 2, d * F (1-d^2/2) ∂volume)/2 := by
  let f (d : ℝ) := 1 - d^2/2
  have anti : StrictAntiOn f (Icc 1 2) := by
    intro a ha b _ hab
    unfold f
    nlinarith [ha.1]
  have im : f '' Icc 1 2 = Icc (-1) (1/2) := by
    have hc : Continuous f := by unfold f; fun_prop
    rw [hc.continuousOn.image_Icc_of_antitoneOn (by norm_num) anti.antitoneOn]
    norm_num [f]
  have deriv : ∀ d ∈ Icc 1 2, HasDerivWithinAt f (-d) (Icc 1 2) d := by
    intro d _
    have hd := ((hasDerivAt_pow 2 d).div_const (2 : ℝ)).const_sub 1
    convert hd.hasDerivWithinAt using 1
    ring
  have eq := integral_image_eq_integral_abs_deriv_smul (f' := fun d => -d)
    measurableSet_Icc deriv anti.injOn F
  rw [im] at eq
  have sub : Icc (-1 : ℝ) (1/2) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  rw [orient, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left sub,integral_smul_measure,eq,ENNReal.toReal_inv,
    smul_eq_mul,div_eq_mul_inv,mul_comm]
  norm_num
  have h : (∫ d in Icc (1 : ℝ) 2, |d| * F (f d)) =
      ∫ d in Icc (1 : ℝ) 2, d * F (f d) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro d hd
    dsimp only
    rw [abs_of_nonneg (le_trans zero_le_one hd.1)]
  rw [h]

end PHYS437.BridgeThreshold

