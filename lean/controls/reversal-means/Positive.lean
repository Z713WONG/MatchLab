import BridgeReversal
open PHYS437.BridgeReversal

example :
    mean treated line < mean initial line := by
  have h := meanCounterexample.2.2.2.2
  have a : mean initial line = 13/10 := h.1
  have b : mean treated line = 28/25 := h.2.1
  have witness : mean treated line < mean initial line := by
    rw [a, b]
    decide +kernel
  have _excluded : ¬ (mean initial line < mean treated line) := by
    rw [a, b]
    decide +kernel
  exact witness

#check Nat
