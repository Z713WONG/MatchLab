import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Metric WithLp
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

/-- Euclidean three-space, split into an axis and a transverse plane. -/
abbrev Space := WithLp 2 (ℝ × ℂ)

def axis (a : ℝ) : Space := toLp 2 (a,0)

theorem norm_axis (a : ℝ) : ‖axis a‖ = |a| := by
  have h := prod_norm_sq_eq_of_L2 (axis a)
  change ‖axis a‖ ^ 2 = ‖a‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 at h
  rw [Real.norm_eq_abs, norm_zero] at h
  nlinarith [norm_nonneg (axis a), abs_nonneg a]

theorem disk_section {R : ℝ} (hR : 0 ≤ R) (x : ℝ) (z : ℂ) :
    toLp 2 (x,z) ∈ closedBall (0 : Space) R ↔ x^2 + ‖z‖^2 ≤ R^2 := by
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hR,
    prod_norm_sq_eq_of_L2]
  simp

theorem slicing {A : Set Space} (hm : MeasurableSet A) (hf : volume A ≠ ∞) :
    volume.real A =
    ∫ x : ℝ, volume.real {z : ℂ | toLp 2 (x,z) ∈ A} := by
  let B := toLp 2 ⁻¹' A
  have hb : MeasurableSet B := (volume_preserving_toLp ℝ ℂ).measurable hm
  have v : (volume.prod volume) B = volume A := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_toLp ℝ ℂ).measure_preimage hm.nullMeasurableSet
  have hi : Integrable (B.indicator (1 : ℝ × ℂ → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hb).2 (integrableOn_const (v ▸ hf))
  rw [Measure.real_def, ← v, ← Measure.real_def, ← integral_indicator_one hb,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  have hx : MeasurableSet (Prod.mk x ⁻¹' B) :=
    hb.preimage (measurable_const.prodMk measurable_id)
  rw [show {z : ℂ | toLp 2 (x,z) ∈ A} = Prod.mk x ⁻¹' B from rfl, ← integral_indicator_one hx]
  congr 1

def capRegion (R : ℝ) (s : Set ℝ) : Set Space :=
  closedBall 0 R ∩ (fun x : Space => x.fst) ⁻¹' s

theorem cap_meas (R : ℝ) {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (capRegion R s) :=
  measurableSet_closedBall.inter (hs.preimage (measurable_fst.comp
    (volume_preserving_ofLp ℝ ℂ).measurable))

theorem cap_finite (R : ℝ) (s : Set ℝ) : volume (capRegion R s) ≠ ∞ :=
  ne_top_of_le_ne_top (isCompact_closedBall (0 : Space) R).measure_lt_top.ne
    (measure_mono inter_subset_left)

theorem cap_integral {R b : ℝ} (hb : 0 ≤ b) (le : b ≤ R) {s : Set ℝ}
    (hm : MeasurableSet s) (ha : s =ᵐ[volume] Ioi b) :
    volume.real (capRegion R s) = π * (R-b)^2 * (2*R+b) / 3 := by
  rw [slicing (cap_meas R hm) (cap_finite R s)]
  have eq : (fun x : ℝ => volume.real {z : ℂ | toLp 2 (x,z) ∈ capRegion R s}) =ᵐ[volume]
      (Ioc b R).indicator (fun x => π * (R^2 - x^2)) := by
    filter_upwards [ha] with x hx
    have H : x ∈ s ↔ b < x := hx
    by_cases hc : x ∈ Ioc b R
    · rw [indicator_of_mem hc]
      have nn : 0 ≤ R^2 - x^2 := by nlinarith [hc.1, hc.2]
      have e : {z : ℂ | toLp 2 (x,z) ∈ capRegion R s} =
          closedBall 0 (Real.sqrt (R^2 - x^2)) := by
        ext z
        change (toLp 2 (x,z) ∈ closedBall (0 : Space) R ∧ x ∈ s) ↔ _
        rw [disk_section (hb.trans le), H, and_iff_left hc.1, mem_closedBall, dist_zero_right,
          Real.le_sqrt (norm_nonneg _) nn]
        constructor <;> intro h <;> linarith
      rw [e, Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt nn,
        ENNReal.coe_toReal]
      exact mul_comm _ _
    · rw [indicator_of_notMem hc]
      have e : {z : ℂ | toLp 2 (x,z) ∈ capRegion R s} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        have h := (disk_section (hb.trans le) x z).mp hz.1
        have hx' := H.mp hz.2
        exact hc ⟨hx', by nlinarith [sq_nonneg ‖z‖]⟩
      rw [e, measureReal_empty]
  rw [integral_congr_ae eq, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun x : ℝ => x^2) volume b R from
        (continuous_id.pow 2).intervalIntegrable _ _), intervalIntegral.integral_const,
    integral_pow]
  norm_num
  ring

theorem closed_ae_open (x : ℝ) : Ici x =ᵐ[volume] Ioi x := by
  have a : ∀ᵐ y : ℝ, y ≠ x := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := volume) x)
  filter_upwards [a] with y hy
  exact ⟨fun h => lt_of_le_of_ne h hy.symm, fun h => (show x < y from h).le⟩

end PHYS437.ExclusionGeometry
