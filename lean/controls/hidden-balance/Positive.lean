import HiddenStructure
open PHYS437.HiddenStructure

set_option maxRecDepth 10000
example :
    (word false false).count true = 576 := by
  have witness : (word false false).count true = 576 := (balanced false false).1
  have _excluded : ¬ ((word false false).count true = 575) := by rw [witness]; decide
  exact witness

#check Nat
