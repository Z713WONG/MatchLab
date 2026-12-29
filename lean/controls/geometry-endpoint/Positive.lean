import ExclusionGeometry
open PHYS437.ExclusionGeometry

example :
    0.50624156485886 < reference / (33/8) := by
  have witness := threshold_enclosure.1
  have _excluded := not_le_of_gt witness
  exact witness

#check Nat
