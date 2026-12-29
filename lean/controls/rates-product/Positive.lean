import PrescribedRates
open PHYS437.PrescribedRates

example :
    (1/2 : ℝ)^2 < (3/5)*(9/20) := by
  have value : (3/5 : ℝ)*(9/20) = 27/100 := by norm_num
  have witness : (1/2 : ℝ)^2 < (3/5)*(9/20) := by rw [value]; norm_num
  have _excluded := not_lt_of_ge witness.le
  exact witness

#check Nat
