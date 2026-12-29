import BridgeThreshold.Capture
import BridgeThreshold.Tail
import Mathlib.MeasureTheory.Integral.Prod

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

abbrev Pose := Spacing × ℝ
def allowed : Set Pose := {p | -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ 1 ≤ coreSq p.1.val p.2}
def bridgeSet : Set Pose := {p | captured p.1.val p.2}
def dangling : Set Pose := allowed \ bridgeSet
def distance (p : Pose) := Real.sqrt (coreSq p.1.val p.2)
def release (q : ℝ) (T : Pose → ℝ) (p : Pose) :=
  lens q p.1.val + lens q 1 + lens q (distance p) - T p

def H1 (q : ℝ) (T : Pose → ℝ) : Prop :=
  Measurable T ∧ ∀ p ∈ allowed, 0 ≤ T p ∧ T p ≤ lens q p.1.val

def bridgeMin (q : ℝ) := exp ((lens q 1 + lens q (217/200))/5)
def emptyMax (q : ℝ) := exp (lens q 1 / 5)
def poseMax (q : ℝ) := exp (3*lens q 1/5)
def nonMax (q : ℝ) := (4*emptyMax q + poseMax q)/5

theorem lens_nonneg {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) : 0 ≤ lens q d := by
  by_cases e : d < 1+q
  · exact (lens_positive hq hd e).le
  · rw [lens_zero (le_of_not_gt e)]

theorem zero_H1 {q : ℝ} (hq : 0 < q) : H1 q (fun _ => 0) :=
  ⟨measurable_const, fun p _ => ⟨le_rfl, lens_nonneg hq (le_trans zero_le_one p.1.property)⟩⟩

theorem bridge_allowed : bridgeSet ⊆ allowed := fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem allowed_measurable : MeasurableSet allowed := by
  have hm : Measurable (fun p : Pose => coreSq p.1.val p.2) := by
    unfold coreSq
    fun_prop
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter (measurableSet_le measurable_const hm))

theorem bridge_measurable : MeasurableSet bridgeSet := by
  have hm : Measurable (fun p : Pose => patchSq p.1.val p.2) := by
    unfold patchSq polar
    fun_prop
  have eq : bridgeSet = allowed ∩ {p | patchSq p.1.val p.2 ≤ 137*137} := by
    ext p
    simp only [bridgeSet, allowed, captured, mem_ofPred_eq, mem_inter_iff, and_assoc]
  rw [eq]
  exact allowed_measurable.inter (measurableSet_le hm measurable_const)

theorem lens_measurable (q : ℝ) : Measurable (lens q) := by
  unfold lens
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
  · fun_prop
  · exact measurable_const

theorem release_measurable {q : ℝ} {T : Pose → ℝ} (h : H1 q T) : Measurable (release q T) := by
  have hd : Measurable distance := by
    unfold distance coreSq
    fun_prop
  exact (((((lens_measurable q).comp (measurable_subtypeVal.comp measurable_fst)).add
    measurable_const).add ((lens_measurable q).comp hd)).sub h.1)

theorem distance_bounds {p : Pose} (hc : p ∈ bridgeSet) :
    distance p ≤ 217/200 ∧ (distance p = 217/200 → 200*p.1.val = 417) := by
  have h := captured_core_bound _ _ p.1.property hc
  unfold distance
  constructor
  · rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [h.1]⟩
  · intro e
    have hsq := Real.sq_sqrt (show 0 ≤ coreSq p.1.val p.2 from le_trans zero_le_one hc.2.2.1)
    rw [e] at hsq
    exact (h.2.mp (by linarith)).1

theorem pose_upper {q : ℝ} {T : Pose → ℝ} (hq : 0 < q) (h : H1 q T)
    {p : Pose} (ha : p ∈ allowed) : exp (release q T p/5) ≤ poseMax q := by
  have hd : 1 ≤ distance p := by
    rw [distance, Real.le_sqrt zero_le_one (le_trans zero_le_one ha.2.2), one_pow]
    exact ha.2.2
  rw [poseMax, Real.exp_le_exp]
  unfold release
  linarith [(h.2 p ha).1, lens_antitone hq zero_le_one (show 1 ≤ p.1.val from p.1.property),
    lens_antitone hq zero_le_one hd]

theorem pose_lower {q : ℝ} {T : Pose → ℝ} (hq : 0 < q) (h : H1 q T)
    {p : Pose} (hc : p ∈ bridgeSet) : bridgeMin q ≤ exp (release q T p/5) := by
  rw [bridgeMin, Real.exp_le_exp]
  unfold release
  linarith [(h.2 p (bridge_allowed hc)).2,
    lens_antitone hq (show 0 ≤ distance p from sqrt_nonneg _) (distance_bounds hc).1]

theorem pose_strict {q : ℝ} {T : Pose → ℝ} (hq : 17/200 < q) (h : H1 q T)
    {p : Pose} (hc : p ∈ bridgeSet) (hw : p.1 ∈ interior) :
    bridgeMin q < exp (release q T p/5) := by
  have d := distance_bounds hc
  have hd := d.1.lt_of_ne (fun e => hw.2.ne (d.2 e))
  rw [bridgeMin, Real.exp_lt_exp]
  unfold release
  linarith [(h.2 p (bridge_allowed hc)).2,
    lens_strict (by linarith : 0 < q) (show 0 ≤ distance p from sqrt_nonneg _) hd (by linarith)]
end
end PHYS437.BridgeThreshold

