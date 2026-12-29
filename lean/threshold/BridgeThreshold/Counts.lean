import Std
namespace PHYS437.BridgeThreshold

/-- Integer weights after clearing denominators. The inequalities are cross products. -/
theorem odds_probability_counts (b n c m : Nat) :
    b * m < c * n ↔ b * (m + c) < c * (n + b) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b c, Nat.add_lt_add_iff_right]

/-- Removing captured weight decreases an average exactly when the removed
multiplier is larger, expressed without division. -/
theorem remove_capture_counts (n m b c : Nat) :
    n * c < m * b ↔ n * (m + c) < m * (n + b) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm n m, Nat.add_lt_add_iff_left]

end PHYS437.BridgeThreshold
