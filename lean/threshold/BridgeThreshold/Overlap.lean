import BridgeThreshold.Pose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

abbrev Point := ℝ × ℝ × ℝ
def radius (q : ℝ) := (1 + q)/2
def crowder (q : ℝ) := π*q^3/6
def pairRegion (q s : ℝ) : Set Point := {x |
  x.1^2 + x.2.1^2 + x.2.2^2 ≤ (radius q)^2 ∧
  x.1^2 + x.2.1^2 + (x.2.2-s)^2 ≤ (radius q)^2}

def tripleRegion (q : ℝ) : Set (Pose × Point) := {r |
  r.2 ∈ pairRegion q r.1.1.val ∧
  (r.2.1 - √(1-r.1.2^2))^2 + r.2.2.1^2 + (r.2.2.2-r.1.2)^2 ≤ (radius q)^2}

def triple (q : ℝ) (p : Pose) : ℝ := volume.real (Prod.mk p ⁻¹' tripleRegion q) / crowder q

def capHeight (q s : ℝ) := max (radius q - s/2) 0
def capPair (q s : ℝ) := 2 * (π * (capHeight q s)^2 * (radius q - capHeight q s/3))

/-- External Euclidean integration step, including tangency. -/
def H2 (q : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → volume (pairRegion q s) = ENNReal.ofReal (capPair q s)

theorem triple_measurable (q : ℝ) : Measurable (triple q) := by
  have hm : MeasurableSet (tripleRegion q) := by
    unfold tripleRegion pairRegion
    simp only [mem_ofPred_eq]
    simp only [ofPred_and]
    apply MeasurableSet.inter
    · apply MeasurableSet.inter
      · exact measurableSet_le (by fun_prop) measurable_const
      · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
  exact (measurable_measure_prodMk_left hm).ennreal_toReal.div_const _

theorem cap_pair_eq {q s : ℝ} (hq : 0 < q) : capPair q s = crowder q * lens q s := by
  unfold capPair capHeight crowder radius
  by_cases h : s < 1+q
  · rw [max_eq_left (by linarith : 0 ≤ (1+q)/2-s/2), lens, ite_eq_left h]
    field_simp
    ring
  · rw [max_eq_right (by linarith : (1+q)/2-s/2 ≤ 0), lens_zero (le_of_not_gt h)]
    ring

theorem normalized_pair {q s : ℝ} (hq : 0 < q) (h : H2 q) (hs : 1 ≤ s) :
    volume.real (pairRegion q s) / crowder q = lens q s := by
  have hv : 0 < crowder q := by unfold crowder; positivity
  rw [Measure.real,h s hs, cap_pair_eq hq, ENNReal.toReal_ofReal
    (mul_nonneg hv.le (lens_nonneg hq (by linarith)))]
  field_simp

theorem triple_H1 {q : ℝ} (hq : 0 < q) (h : H2 q) : H1 q (triple q) := by
  refine ⟨triple_measurable q, ?_⟩
  intro p _
  have hv : 0 < crowder q := by unfold crowder; positivity
  unfold triple
  refine ⟨div_nonneg measureReal_nonneg hv.le, ?_⟩
  rw [← normalized_pair hq h (show 1 ≤ p.1.val from p.1.property)]
  apply div_le_div_of_nonneg_right _ hv.le
  refine measureReal_mono ?_ ?_
  · exact fun x hx => hx.1
  rw [h _ p.1.property]
  exact ENNReal.ofReal_ne_top

theorem collinear_triple_eq (q : ℝ) (s : Spacing) :
    Prod.mk (s,(1:ℝ)) ⁻¹' tripleRegion q = pairRegion q s.val := by
  ext x
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h,?_⟩
    change (x.1 - √(1-(1:ℝ)^2))^2 + x.2.1^2 + (x.2.2-1)^2 ≤ (radius q)^2
    norm_num
    exact collinear_triple (r2 := x.1^2+x.2.1^2) (z := x.2.2) (radius := radius q)
      zero_le_one (show 1 ≤ s.val from s.property) (by simpa [inSlice] using h.1) h.2

theorem collinear_volume {q : ℝ} (hq : 0 < q) (h : H2 q) (s : Spacing) :
    triple q (s,1) = lens q s.val := by
  rw [triple, collinear_triple_eq]
  exact normalized_pair hq h s.property
end
end PHYS437.BridgeThreshold


