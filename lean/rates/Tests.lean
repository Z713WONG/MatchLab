import PrescribedRates
open PHYS437.PrescribedRates
example : (3/5:ℝ)*(9/20) > (1/2)^2 := by norm_num
example : score (fun n => (1/2:ℝ)^n) (3/2) 0 = score (fun n => (1/2:ℝ)^n) (3/2) 1 := by
  norm_num [score]
example : selected 3 1 false = true ∧ selected 3 1 true = false := by
  norm_num [selected, rate]
