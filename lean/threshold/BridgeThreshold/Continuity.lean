import BridgeThreshold.Physical
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real Filter Topology Metric
open PHYS437.ExclusionGeometry (split_preserves splitPoint split_dist axis)
noncomputable section

theorem lens_continuous (q : ℝ) : Continuous (lens q) := by
  have e : lens q = fun d : ℝ => (2*q+2+d)*max (1+q-d) 0 ^ 2/(2*q*q*q) := by
    funext d
    unfold lens
    split
    · rename_i h
      rw [max_eq_left (by linarith : 0 ≤ 1+q-d)]
    · rename_i h
      rw [max_eq_right (by linarith : 1+q-d ≤ 0)]
      simp
  rw [e]
  fun_prop

theorem axis_ae_off (a r : ℝ) (hr : 0 < r) :
    ∀ᵐ x : Point ∂volume, x.1^2 + x.2.1^2 + (x.2.2-a)^2 ≠ r^2 := by
  have h : volume (splitPoint ⁻¹' sphere (axis a) r) = 0 := by
    rw [split_preserves.measure_preimage (isClosed_sphere.measurableSet.nullMeasurableSet),
      Measure.addHaar_sphere]
  rw [ae_iff]
  apply measure_mono_null _ h
  intro x hx
  change ¬ ¬ (x.1^2 + x.2.1^2 + (x.2.2-a)^2 = r^2) at hx
  change splitPoint x ∈ sphere (axis a) r
  rw [mem_sphere]
  have he := (split_dist x a).trans (not_not.mp hx)
  nlinarith [show 0 ≤ dist (splitPoint x) (axis a) from dist_nonneg]

theorem axis_ball_meas (r : ℝ) :
    MeasurableSet {x : Point | x.1^2+x.2.1^2+x.2.2^2 ≤ r^2} :=
  measurableSet_le (by fun_prop) measurable_const

theorem axis_ball_finite (r : ℝ) (hr : 0 < r) :
    volume {x : Point | x.1^2+x.2.1^2+x.2.2^2 ≤ r^2} ≠ ⊤ := by
  have h := ExclusionGeometry.product_lens hr.le (le_refl (0 : ℝ))
  simp only [sub_zero,and_self] at h
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem region_meas (q : ℝ) (p : Pose) :
    MeasurableSet (Prod.mk p ⁻¹' tripleRegion q) := by
  change MeasurableSet {x : Point |
    (x.1^2 + x.2.1^2 + x.2.2^2 ≤ (radius q)^2 ∧
    x.1^2 + x.2.1^2 + (x.2.2-p.1.val)^2 ≤ (radius q)^2) ∧
    (x.1 - √(1-p.2^2))^2 + x.2.1^2 + (x.2.2-p.2)^2 ≤ (radius q)^2}
  simp only [ofPred_and]
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · exact axis_ball_meas _
    · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const

theorem stable_sign {f : Pose → ℝ} {p : Pose} (hc : ContinuousAt f p)
    {b : ℝ} (h : f p ≠ b) : ∀ᶠ t in 𝓝 p, f t ≤ b ↔ f p ≤ b := by
  rcases lt_or_gt_of_ne h with hl|hg
  · filter_upwards [hc.eventually_lt continuousAt_const hl] with t ht
    exact iff_of_true ht.le hl.le
  · filter_upwards [continuousAt_const.eventually_lt hc hg] with t ht
    exact iff_of_false ht.not_ge hg.not_ge

theorem stable_region {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x : Point ∂volume, ∀ᶠ p in 𝓝 (pole,(1:ℝ)),
    x ∈ Prod.mk p ⁻¹' tripleRegion q ↔ x ∈ Prod.mk (pole,(1:ℝ)) ⁻¹' tripleRegion q := by
  have hr : 0 < radius q := by unfold radius; positivity
  filter_upwards [axis_ae_off pole.val _ hr, axis_ae_off 1 _ hr] with x hx hy
  let f (p : Pose) := x.1^2+x.2.1^2+(x.2.2-p.1.val)^2
  let g (p : Pose) := (x.1-√(1-p.2^2))^2+x.2.1^2+(x.2.2-p.2)^2
  have hf : ContinuousAt f (pole,1) := by unfold f; fun_prop
  have hg : ContinuousAt g (pole,1) := by unfold g; fun_prop
  have hne : g (pole,1) ≠ (radius q)^2 := by simpa [g] using hy
  filter_upwards [stable_sign hf hx,stable_sign hg hne] with p h1 h2
  exact and_congr (and_congr Iff.rfl h1) h2

theorem triple_continuousAt {q : ℝ} (hq : 0 < q) :
    ContinuousAt (triple q) (pole,1) := by
  have hr : 0 < radius q := by unfold radius; positivity
  let A := {x : Point | x.1^2+x.2.1^2+x.2.2^2 ≤ (radius q)^2}
  let D (p : Pose) := Prod.mk p ⁻¹' tripleRegion q
  let F (p : Pose) := (D p).indicator (1 : Point → ℝ)
  have he : triple q = fun p => (∫ x, F p x ∂volume) / crowder q := by
    funext p
    rw [triple, ← integral_indicator_one (region_meas q p)]
  rw [he]
  apply ContinuousAt.div_const
  apply continuousAt_of_dominated (F := F) (bound := A.indicator (1 : Point → ℝ))
  · exact Eventually.of_forall fun p => (measurable_const.indicator (region_meas q p)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    apply Eventually.of_forall
    intro x
    by_cases h : x ∈ D p
    · have ha : x ∈ A := h.1.1
      simp [F,h,ha]
    · by_cases ha : x ∈ A <;> simp [F,h,ha]
  · exact (integrable_indicator_iff (axis_ball_meas _)).mpr (integrableOn_const (axis_ball_finite _ hr))
  · filter_upwards [stable_region hq] with x hx
    apply Filter.EventuallyEq.tendsto
    filter_upwards [hx] with p hp
    change (x ∈ D p ↔ x ∈ D (pole,1)) at hp
    by_cases h : x ∈ D p
    · simp [F,h,hp.mp h]
    · simp [F,h,mt hp.mpr h]

theorem pole_continuity {q : ℝ} (hq : 0 < q) : H3 q := by
  have hs : ContinuousAt (fun p : Pose => p.1.val) (pole,1) := by fun_prop
  have hd : ContinuousAt distance (pole,1) := by unfold distance coreSq; fun_prop
  have h : ContinuousAt (factor q (triple q)) (pole,1) := by
    have h1 := (lens_continuous q).continuousAt.comp hs
    have h2 := (lens_continuous q).continuousAt.comp hd
    have hr : ContinuousAt (release q (triple q)) (pole,1) :=
      ((h1.add (continuousAt_const (y := lens q 1))).add h2).sub (triple_continuousAt hq)
    exact Real.continuous_exp.continuousAt.comp (hr.div_const 5)
  intro δ hd'
  obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp h δ hd'
  refine ⟨η,hη,?_⟩
  intro p _ hp1 hp2
  rw [← Real.dist_eq]
  apply he
  rw [Prod.dist_eq,max_lt_iff,Subtype.dist_eq, Real.dist_eq,Real.dist_eq]
  exact ⟨hp1,hp2⟩

end
end PHYS437.BridgeThreshold

