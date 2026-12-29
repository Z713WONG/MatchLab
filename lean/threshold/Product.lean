import Lens
open MeasureTheory Set Metric WithLp
open scoped ENNReal Real
noncomputable section
namespace PHYS437.ExclusionGeometry

def splitPoint (p : ℝ × ℝ × ℝ) : Space :=
  toLp 2 (p.2.2, Complex.measurableEquivRealProd.symm (p.1,p.2.1))

theorem split_preserves : MeasurePreserving splitPoint volume volume := by
  have a := (measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure ℝ) (volume : Measure ℝ)).symm
  have b := Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have c := (MeasurePreserving.id (volume : Measure ℝ)).prod
    Complex.volume_preserving_equiv_real_prod.symm
  exact (volume_preserving_toLp ℝ ℂ).comp (c.comp (b.comp a))

theorem split_dist (p : ℝ × ℝ × ℝ) (a : ℝ) :
    dist (splitPoint p) (axis a)^2 = p.1^2+p.2.1^2+(p.2.2-a)^2 := by
  rw [dist_axis_sq, Complex.sq_norm, Complex.normSq_apply]
  change (p.2.2-a)^2 + (p.1*p.1+p.2.1*p.2.1) = _
  ring

theorem product_lens {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume {p : ℝ × ℝ × ℝ | p.1^2+p.2.1^2+p.2.2^2 ≤ r^2 ∧
      p.1^2+p.2.1^2+(p.2.2-s)^2 ≤ r^2} =
    ENNReal.ofReal (2*(π*(max (r-s/2) 0)^2*(r-max (r-s/2) 0/3))) := by
  have e : {p : ℝ × ℝ × ℝ | p.1^2+p.2.1^2+p.2.2^2 ≤ r^2 ∧
      p.1^2+p.2.1^2+(p.2.2-s)^2 ≤ r^2} =
      splitPoint ⁻¹' lens 0 (axis s) r := by
    ext p
    change _ ↔ dist (splitPoint p) (axis 0) ≤ r ∧ dist (splitPoint p) (axis s) ≤ r
    rw [← sq_le_sq₀ dist_nonneg hr, ← sq_le_sq₀ (show 0 ≤ dist (splitPoint p) (axis s)
      from dist_nonneg) hr, split_dist, split_dist, sub_zero]
    rfl
  have hm : MeasurableSet (lens 0 (axis s) r) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  rw [e, split_preserves.measure_preimage hm.nullMeasurableSet]
  rcases le_total s (2*r) with h|h
  · rw [← ENNReal.ofReal_toReal (lens_finite _ _ _), ← Measure.real_def, axis_lens hs h,
      max_eq_left (by linarith : 0 ≤ r-s/2)]
    congr 1
    ring
  · have h' : 2*r ≤ dist 0 (axis s) := by
      rw [dist_zero_left, norm_axis, abs_of_nonneg hs]
      exact h
    rw [lens_zero _ _ h', max_eq_right (by linarith : r-s/2 ≤ 0)]
    simp

theorem product_lens_q {q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    let r := (1+q)/2
    let h := max (r-s/2) 0
    volume {p : ℝ × ℝ × ℝ | p.1^2+p.2.1^2+p.2.2^2 ≤ r^2 ∧
      p.1^2+p.2.1^2+(p.2.2-s)^2 ≤ r^2} = ENNReal.ofReal (2*(π*h^2*(r-h/3))) :=
  product_lens (by linarith) (by linarith)

end PHYS437.ExclusionGeometry
