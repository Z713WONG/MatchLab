import BridgeReversal
open PHYS437.PoseCompetition

example (m n : Table) (h : H1 m.bath n.bath) :
    (observe .sixty m (2/5) 1).1 < (observe .sixty n (2/5) 1).1 := by
  have box : H1 m.bath n.bath := h
  have witness : (observe .sixty n (2/5) 1).1 < (observe .sixty m (2/5) 1).1 := (reversal_sixty m n box).1
  have _excluded := not_lt_of_ge witness.le
  exact witness

#check Nat
