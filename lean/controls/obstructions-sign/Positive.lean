import StationaryObstructions
open PHYS437.StationaryObstructions

example :
    (directPoly 1 ∅).eval 1 = -16 := by
  have witness : (directPoly 1 ∅).eval 1 = -16 := by rw [directPoly_eval]; norm_num [driveDiff]
  have _excluded : ¬ ((directPoly 1 ∅).eval 1 = 16) := by rw [witness]; norm_num
  exact witness

#check Nat
