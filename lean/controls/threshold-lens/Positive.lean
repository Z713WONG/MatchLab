import BridgeThreshold
open PHYS437.BridgeThreshold

example :
    lens (2 : ℝ) (217/200) = 207858313/128000000 := by
  have witness : lens (2 : ℝ) (217/200) = 207858313/128000000 := size_two_lens
  have _excluded : ¬ (lens (2 : ℝ) (217/200) = 207858314/128000000) := by rw [witness]; norm_num
  exact witness

#check Nat
