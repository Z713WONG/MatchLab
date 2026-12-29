import EnsembleIdentities
open PHYS437.EnsembleIdentities

example :
    HasDerivAt hardLog (1 : ℝ) 0 := by
  have witness := hard_reversal.1
  have _excluded : ¬ HasDerivAt hardLog (1 : ℝ) 0 := by
    intro other
    have he := witness.unique other
    norm_num at he
  exact witness

#check Nat
