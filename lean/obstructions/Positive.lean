import StationaryObstructions
open PHYS437.StationaryObstructions

example : (directPoly 1 ∅).eval 1 = -16 := by
  rw [directPoly_eval]
  norm_num [driveDiff]

example : pathRows (1/2) (1/5) 0 0 0 0 0 0 1 := by
  norm_num [pathRows]

example : (testScores (m:=0) (fun _ => 1/2)).wall (fun _ => 0) (1/2) 0 = 0 := by
  norm_num [testScores]
