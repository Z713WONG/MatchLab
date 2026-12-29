import InteriorStability
open PHYS437.InteriorStability


-- The first row now has an impossible shift of four cells.
def corrupt : List Edge :=
  match g106 with
  | [] => []
  | e :: t => { e with shift := 4 } :: t
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
#check g106_certificate
example :
    certify corrupt 106 231 89 187 3 180 = false := by
  have witness : certify corrupt 106 231 89 187 3 180 = false := by decide +kernel
  have _excluded : ¬ (certify corrupt 106 231 89 187 3 180 = true) := by rw [witness]; decide
  exact witness

#check Nat
