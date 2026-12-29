import ShieldingAndClusters
open PHYS437.ShieldingAndClusters

example :
    cluster.length = 271 := by
  have witness : cluster.length = 270 := exact_counts.2.1
  have _excluded : ¬ (cluster.length = 271) := by rw [witness]; decide
  exact witness

#check Nat
