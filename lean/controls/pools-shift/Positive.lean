import All
open PHYS437.ManyBridges

example :
    synergy referenceBath (shifted (-1)) < 1 := by
  have value : synergy referenceBath (shifted (-1)) = 35/39 := spectator_failure.1
  have witness : synergy referenceBath (shifted (-1)) < 1 := by rw [value]; norm_num
  have _excluded := not_lt_of_ge witness.le
  exact witness

#check Nat
