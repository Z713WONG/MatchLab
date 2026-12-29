import RingOptimization
open PHYS437.RingOptimization

example {B Q q v : ℝ} (hB : 1 ≤ B) (hQ : Critical B Q)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hv : Root B q v) :
    E q v < 0 ↔ Q < q := by
  have witness := (boundary_classification hB hQ hq hv).2.2.1
  have _endpoint : ∃ z, Root B Q z ∧ ¬ (E Q z < 0 ↔ Q ≤ Q) := by
    obtain ⟨z, hz, he⟩ := hQ.2
    exact ⟨z, hz, fun bad => (bad.mpr le_rfl).ne he⟩
  exact witness

#check Nat
