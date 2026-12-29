import MatchingEdgeResponse.Witness
import PartnerVariation.Histogram

set_option autoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Example
open Certificate MeasureTheory PHYS437.PartnerVariation

def observed (xs : List ℕ) := ring20.law ring20.edges (weights xs)
def marginal (xs : List ℕ) := ring20.edgeProb ring20.edges (weights xs) 10

theorem same_observation : observed first = observed second :=
  (ring20.law_eq_iff _ _ _ admissible.xpos).mpr admissible.samePoly

theorem absolute_gap : |marginal first - marginal second| = 934/3763 := by
  rw [abs_sub_comm, show marginal second - marginal first = 934 / 3763 from exact_gap]
  exact abs_of_pos (by norm_num)

theorem deterministic_risk (estimate : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) :
    467/3763 ≤ max |estimate (weights baseline) (observed first) - marginal first|
      |estimate (weights baseline) (observed second) - marginal second| :=
  histogram_lower_bound_20 _ same_observation _ _ absolute_gap estimate

/-- Exact two-point minimax risk with only the baseline and count law observed. -/
theorem cycle_minimax {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsLeast {r : ℝ | ∃ estimate : (ℕ → ℝ) → (ℕ → ℝ) → Ω → ℝ,
      Integrable (estimate (weights baseline) (observed first)) μ ∧
      pairRisk μ (weights baseline) (observed first) (observed second)
        (marginal first) (marginal second) estimate = r}
      (467/3763) := by
  have h := histogram_minimax μ (weights baseline) same_observation
    (marginal first) (marginal second)
  rw [absolute_gap, show (934/3763 : ℝ) / 2 = 467/3763 by norm_num] at h
  exact h

end MatchingEdgeResponse.Example
