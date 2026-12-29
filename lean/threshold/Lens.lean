import Cap
open MeasureTheory Set Metric WithLp
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

def lens (x y : Space) (R : ℝ) := closedBall x R ∩ closedBall y R

theorem lens_finite (x y : Space) (R : ℝ) : volume (lens x y R) ≠ ∞ :=
  ne_top_of_le_ne_top (isCompact_closedBall x R).measure_lt_top.ne
    (measure_mono inter_subset_left)

theorem dist_axis_sq (x : Space) (a : ℝ) :
    dist x (axis a)^2 = (x.fst-a)^2 + ‖x.snd‖^2 := by
  rw [dist_eq_norm, prod_norm_sq_eq_of_L2]
  change ‖x.fst - a‖^2 + ‖x.snd - 0‖^2 = _
  simp

theorem axis_lens {R a : ℝ} (ha : 0 ≤ a) (le : a ≤ 2*R) :
    volume.real (lens 0 (axis a) R) = π*(4*R+a)*(2*R-a)^2/12 := by
  let f (x : Space) := axis a - x
  have mp : MeasurePreserving f volume volume := by
    exact (measurePreserving_add_left volume (axis a)).comp (Measure.measurePreserving_neg volume)
  let U := capRegion R (Ici (a/2))
  let V := capRegion R (Ioi (a/2))
  have e : lens 0 (axis a) R = U ∪ f ⁻¹' V := by
    ext x
    have h : dist x (axis a)^2 = ‖x‖^2 + a^2 - 2*a*x.fst := by
      rw [dist_axis_sq, prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      ring
    change (x ∈ closedBall 0 R ∧ x ∈ closedBall (axis a) R) ↔
      (x ∈ closedBall 0 R ∧ a/2 ≤ x.fst) ∨
        (axis a - x ∈ closedBall 0 R ∧ a/2 < a-x.fst)
    rw [mem_closedBall, dist_zero_right, mem_closedBall, mem_closedBall, dist_zero_right,
      norm_sub_rev, ← dist_eq_norm]
    constructor
    · rintro ⟨h1,h2⟩
      rcases le_or_gt (a/2) x.fst with hx|hx
      · exact .inl ⟨h1,hx⟩
      · exact .inr ⟨h2,by linarith⟩
    · rintro (⟨h1,hx⟩|⟨h2,hx⟩)
      · exact ⟨h1, by nlinarith [show 0 ≤ dist x (axis a) from dist_nonneg, norm_nonneg x]⟩
      · exact ⟨by nlinarith [show 0 ≤ dist x (axis a) from dist_nonneg, norm_nonneg x], h2⟩
  have dis : Disjoint U (f ⁻¹' V) := by
    apply disjoint_left.mpr
    intro x h1 h2
    have u : a/2 ≤ x.fst := h1.2
    have v : a/2 < a - x.fst := h2.2
    linarith
  have mv : MeasurableSet V := cap_meas _ measurableSet_Ioi
  have eq := mp.measure_preimage mv.nullMeasurableSet
  have eq' : volume.real (f ⁻¹' V) = volume.real V := congrArg ENNReal.toReal eq
  rw [e, measureReal_union dis (mp.measurable mv) (cap_finite _ _)
    (ne_top_of_le_ne_top (cap_finite _ _) eq.le), eq']
  have hb : 0 ≤ a/2 := by linarith
  have le' : a/2 ≤ R := by linarith
  unfold U V
  rw [cap_integral hb le' measurableSet_Ici (closed_ae_open _),
    cap_integral hb le' (s := Ioi (a/2)) measurableSet_Ioi (Filter.Eventually.of_forall fun _ => Iff.rfl)]
  ring

theorem lens_to_axis (x y : Space) (R : ℝ) :
    volume (lens x y R) = volume (lens 0 (axis (dist x y)) R) := by
  let z := axis (dist x y)
  have h : ‖y - x‖ = ‖z‖ := by rw [norm_axis, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  let u := (ℝ ∙ ((y-x)-z))ᗮ.reflection
  have hu : u (y-x) = z := Submodule.reflection_sub h
  have mp := u.measurePreserving.comp (measurePreserving_sub_right volume x)
  have e : lens x y R = (u ∘ (fun t => t-x)) ⁻¹' (lens 0 z R) := by
    ext t
    simp only [lens, mem_inter_iff, mem_closedBall, mem_preimage, Function.comp_apply]
    rw [← hu, u.isometry.dist_eq, dist_zero_right, u.norm_map, dist_eq_norm t x,
      dist_eq_norm (t-x), sub_sub_sub_cancel_right, dist_eq_norm t y]
  exact e ▸ mp.measure_preimage
    (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet

theorem lens_volume {R : ℝ} (x y : Space) (h : dist x y ≤ 2*R) :
    volume.real (lens x y R) = π*(4*R+dist x y)*(2*R-dist x y)^2/12 := by
  rw [Measure.real_def, lens_to_axis]
  exact axis_lens dist_nonneg h

theorem lens_zero {R : ℝ} (x y : Space) (h : 2*R ≤ dist x y) :
    volume (lens x y R) = 0 := by
  rcases h.eq_or_lt with e|lt
  · rw [← measureReal_eq_zero_iff (lens_finite x y R), lens_volume _ _ e.ge, ← e]
    ring
  · have he : lens x y R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have u := mem_closedBall.mp hz.1
      have v := mem_closedBall.mp hz.2
      linarith [dist_triangle x z y, dist_comm z x]
    rw [he, measure_empty]

end PHYS437.ExclusionGeometry
