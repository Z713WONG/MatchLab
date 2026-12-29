import EarlyPhases
open PHYS437.EarlyPhases

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
example :
    wins ⟨182597999000000,182598001000000⟩ 7 8 4 := by
  have witness := sample
  have _excluded : ¬ (wins ⟨182597999000000,182598001000000⟩ 7 8 4) := by decide +kernel
  exact witness

#check Nat
