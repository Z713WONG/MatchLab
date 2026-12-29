import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What can the exact count histogram tell us about a designated edge?

Fix the target label. The observer receives a common baseline of type B and
the complete count law of type H. No assignment label is given. The two
possible designated marginals are x and y. Neither a site distance nor a
spatial average is used. Equality of observations and the numerical gap
are supplied by the matching application.
-/

namespace PHYS437.PartnerVariation

open MeasureTheory

variable {B H : Type*}

private theorem sum_error (x y z : ℝ) : |x - y| ≤ |z - x| + |z - y| := by
  rw [abs_sub_comm z x]
  exact abs_sub_le x z y

private theorem half_le {d a b : ℝ} (h : d ≤ a + b) : d / 2 ≤ max a b := by
  linarith only [h, le_max_left a b, le_max_right a b]

/-- Any real-valued function of the common baseline and full histogram. -/
theorem histogram_lower_bound (base : B) {hx hy : H} (h : hx = hy)
    (x y : ℝ) (estimate : B → H → ℝ) :
    |x - y| / 2 ≤ max |estimate base hx - x| |estimate base hy - y| := by
  subst hy
  exact half_le (sum_error x y _)

/-- The numerical consequence for a pair with the specified edge gap. -/
theorem histogram_lower_bound_20 (base : B) {hx hy : H} (h : hx = hy)
    (x y : ℝ) (gap : |x - y| = 934 / 3763) (estimate : B → H → ℝ) :
    467 / 3763 ≤ max |estimate base hx - x| |estimate base hy - y| := by
  have bound := histogram_lower_bound base h x y estimate
  rw [gap] at bound
  linarith only [bound]

/-- For the fixed two-point experiment the known pair determines a
constant estimate. It does not depend on which assignment was used. -/
theorem midpoint_attains (x y : ℝ) :
    |(x + y) / 2 - x| = |x - y| / 2 ∧ |(x + y) / 2 - y| = |x - y| / 2 := by
  rw [show (x + y) / 2 - x = (y - x) / 2 by linarith,
      show (x + y) / 2 - y = (x - y) / 2 by linarith,
      abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_sub_comm y x]
  exact ⟨rfl, rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Maximum of the two expected absolute losses on the common seed space.
The lower bound requires integrable output at the observed input only. -/
noncomputable def pairRisk (μ : Measure Ω) (base : B) (hx hy : H)
    (x y : ℝ) (estimate : B → H → Ω → ℝ) : ℝ :=
  max (∫ ω, |estimate base hx ω - x| ∂μ) (∫ ω, |estimate base hy ω - y| ∂μ)

/-- A common seed distribution gives the same output law on equal inputs. -/
theorem randomized_lower_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : B) {hx hy : H} (h : hx = hy) (x y : ℝ)
    (estimate : B → H → Ω → ℝ) (hi : Integrable (estimate base hx) μ) :
    |x - y| / 2 ≤ pairRisk μ base hx hy x y estimate := by
  subst hy
  let f := estimate base hx
  have ix : Integrable (fun ω => |f ω - x|) μ := (hi.sub (integrable_const x)).abs
  have iy : Integrable (fun ω => |f ω - y|) μ := (hi.sub (integrable_const y)).abs
  have pointwise : (fun _ : Ω => |x - y|) ≤
      (fun ω => |f ω - x|) + (fun ω => |f ω - y|) := fun ω => sum_error x y (f ω)
  have bound := integral_mono (integrable_const _) (ix.add iy) pointwise
  simp only [Pi.add_apply, integral_add ix iy, integral_const, probReal_univ,
    one_smul] at bound
  exact half_le bound

theorem randomized_lower_bound_20 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : B) {hx hy : H} (h : hx = hy) (x y : ℝ) (gap : |x - y| = 934 / 3763)
    (estimate : B → H → Ω → ℝ) (hi : Integrable (estimate base hx) μ) :
    467 / 3763 ≤ pairRisk μ base hx hy x y estimate := by
  have bound := randomized_lower_bound μ base h x y estimate hi
  rw [gap] at bound
  linarith only [bound]

/-- Exact minimum over all integrable randomized rules for the known pair.
The witnessing rule is deterministic and ignores both inputs and the seed. -/
theorem histogram_minimax (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : B) {hx hy : H} (h : hx = hy) (x y : ℝ) :
    IsLeast {r : ℝ | ∃ estimate : B → H → Ω → ℝ,
      Integrable (estimate base hx) μ ∧ pairRisk μ base hx hy x y estimate = r}
      (|x - y| / 2) := by
  constructor
  · refine ⟨fun _ _ _ => (x + y) / 2, integrable_const _, ?_⟩
    simp [pairRisk, (midpoint_attains x y).1, (midpoint_attains x y).2]
  · rintro r ⟨estimate, hi, rfl⟩
    exact randomized_lower_bound μ base h x y estimate hi

end PHYS437.PartnerVariation
