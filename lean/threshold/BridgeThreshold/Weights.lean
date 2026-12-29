import BridgeThreshold.Pose
import BridgeThreshold.Laws

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

def angles (A : Set Pose) (s : Spacing) := {x : ℝ | (s,x) ∈ A}
def mass (A : Set Pose) (s : Spacing) := orient.real (angles A s)
def sector (A : Set Pose) (F : Pose → ℝ) (s : Spacing) :=
  ∫ x in angles A s, F (s,x) ∂orient

def Bzero (u : ℝ) (s : Spacing) := u/4 * mass bridgeSet s
def Nzero (s : Spacing) := 1 + mass dangling s/4
def factor (q : ℝ) (T : Pose → ℝ) (p : Pose) := exp (release q T p/5)
def Bphi (q : ℝ) (T : Pose → ℝ) (u : ℝ) (s : Spacing) :=
  u/4 * sector bridgeSet (factor q T) s
def Nphi (q : ℝ) (T : Pose → ℝ) (s : Spacing) :=
  exp (lens q s.val/5) + sector dangling (factor q T) s/4

theorem angles_measurable {A : Set Pose} (ha : MeasurableSet A) (s : Spacing) :
    MeasurableSet (angles A s) := (measurable_const.prodMk measurable_id) ha

theorem sector_measurable {A : Set Pose} {F : Pose → ℝ} (ha : MeasurableSet A)
    (hf : Measurable F) : Measurable (sector A F) := by
  have := orient_prob
  have h := (hf.indicator ha).stronglyMeasurable.integral_prod_right' (ν := orient)
  have e : sector A F = fun s => ∫ x, A.indicator F (s,x) ∂orient := by
    funext s
    rw [sector, ← integral_indicator (angles_measurable ha s)]
    congr 1
  exact e.symm ▸ h.measurable

theorem mass_sector (A : Set Pose) : mass A = sector A (fun _ => 1) := by
  funext s
  rw [sector, setIntegral_const, smul_eq_mul, mul_one, mass]

theorem mass_range (A : Set Pose) (s : Spacing) : 0 ≤ mass A s ∧ mass A s ≤ 1 := by
  have := orient_prob
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem orient_interior (s : Spacing) : 0 < orient (angles bridgeSet s) ↔ s ∈ interior := by
  change 0 < orient (angles bridgeSet s) ↔ window s.val
  rw [← capture_volume_pos_iff s.val s.property]
  change 0 < orient {μ : ℝ | captured s.val μ} ↔ _
  have sub : {μ : ℝ | captured s.val μ} ⊆ Icc (-1 : ℝ) 1 := fun _ h => ⟨h.1,h.2.1⟩
  rw [orient, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
    inter_eq_self_of_subset_left sub, ENNReal.mul_pos_iff, and_iff_right (by norm_num)]

theorem mass_interior (s : Spacing) : 0 < mass bridgeSet s ↔ s ∈ interior := by
  have := orient_prob
  rw [mass, Measure.real, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _),
    orient_interior]

theorem dangling_measurable : MeasurableSet dangling := allowed_measurable.diff bridge_measurable

theorem uncrowded_legal {u : ℝ} (hu : 0 < u) : legalWeights (Bzero u) Nzero := by
  have non (s : Spacing) : 0 < Nzero s := by
    unfold Nzero
    linarith [(mass_range dangling s).1]
  have pos (s : Spacing) : 0 ≤ Bzero u s :=
    mul_nonneg (by positivity) (mass_range _ _).1
  constructor
  · intro s
    exact ⟨pos s, by rw [Bzero, mul_pos_iff_of_pos_left (by positivity), mass_interior], non s⟩
  · intro ν hν
    have m (A : Set Pose) (h : MeasurableSet A) : Measurable (mass A) := by
      rw [mass_sector]
      exact sector_measurable h measurable_const
    constructor
    · apply Integrable.of_bound (Measurable.const_mul (m _ bridge_measurable) (u/4)).aestronglyMeasurable (u/4)
      apply Filter.Eventually.of_forall
      intro s
      change ‖Bzero u s‖ ≤ u/4
      rw [Real.norm_eq_abs, abs_of_nonneg (pos s)]
      exact mul_le_of_le_one_right (by positivity) (mass_range _ _).2
    · apply Integrable.of_bound (Measurable.const_add ((m _ dangling_measurable).div_const 4) 1).aestronglyMeasurable 2
      apply Filter.Eventually.of_forall
      intro s
      change ‖Nzero s‖ ≤ 2
      rw [Real.norm_eq_abs, abs_of_pos (non s), Nzero]
      linarith [(mass_range dangling s).2]

variable {q : ℝ} {T : Pose → ℝ} {A : Set Pose}
theorem factor_measurable (h : H1 q T) : Measurable (factor q T) :=
  ((release_measurable h).div_const 5).exp

theorem sector_integrable (hq : 0 < q) (h : H1 q T) (ha : MeasurableSet A)
    (sub : A ⊆ allowed) (s : Spacing) :
    IntegrableOn (fun x => factor q T (s,x)) (angles A s) orient := by
  have := orient_prob
  apply Integrable.of_bound ((factor_measurable h).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (poseMax q)
  apply (ae_restrict_mem (angles_measurable ha s)).mono
  intro x hx
  change ‖exp (release q T (s,x)/5)‖ ≤ poseMax q
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact pose_upper hq h (sub hx)

theorem sector_upper (hq : 0 < q) (h : H1 q T) (ha : MeasurableSet A)
    (sub : A ⊆ allowed) (s : Spacing) :
    sector A (factor q T) s ≤ mass A s * poseMax q := by
  have := orient_prob
  rw [mass, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (sector_integrable hq h ha sub s) (integrable_const _)
    (angles_measurable ha s) fun _ hx => pose_upper hq h (sub hx)

theorem sector_lower (hq : 0 < q) (h : H1 q T) (s : Spacing) :
    mass bridgeSet s * bridgeMin q ≤ sector bridgeSet (factor q T) s := by
  have := orient_prob
  rw [mass, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _)
    (sector_integrable hq h bridge_measurable bridge_allowed s)
    (angles_measurable bridge_measurable s) fun _ hx => pose_lower hq h hx

theorem sector_strict (hq : 17/200 < q) (h : H1 q T) (s : Spacing) (hs : s ∈ interior) :
    mass bridgeSet s * bridgeMin q < sector bridgeSet (factor q T) s := by
  have := orient_prob
  have hlt (x : ℝ) (hx : x ∈ angles bridgeSet s) : bridgeMin q < factor q T (s,x) :=
    pose_strict hq h hx hs
  have hi := sector_integrable (by linarith : 0 < q) h bridge_measurable bridge_allowed s
  have hi' : IntegrableOn (fun _ => bridgeMin q) (angles bridgeSet s) orient := integrable_const _
  rw [mass, ← smul_eq_mul, ← setIntegral_const, sector, ← sub_pos, ← integral_sub hi hi']
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun x => factor q T (s,x) - bridgeMin q)
    ((ae_restrict_mem (angles_measurable bridge_measurable s)).mono
      fun x hx => sub_nonneg.mpr (hlt x hx).le) (hi.sub hi')).mpr
  exact ((orient_interior s).mpr hs).trans_le
    (measure_mono fun x hx => ⟨(sub_pos.mpr (hlt x hx)).ne',hx⟩)
end
end PHYS437.BridgeThreshold
