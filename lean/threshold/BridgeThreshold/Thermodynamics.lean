import BridgeThreshold.Weights

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

variable {q u : ℝ} {T : Pose → ℝ}

theorem empty_upper (hq : 0 < q) (s : Spacing) : exp (lens q s.val/5) ≤ emptyMax q :=
  exp_le_exp.mpr (div_le_div_of_nonneg_right
    (lens_antitone hq zero_le_one (show 1 ≤ s.val from s.property)) (by norm_num))

theorem bridge_weak (hq : 0 < q) (h : H1 q T) (hu : 0 < u) (s : Spacing) :
    bridgeMin q * Bzero u s ≤ Bphi q T u s := by
  unfold Bzero Bphi
  rw [mul_comm (bridgeMin q), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sector_lower hq h s) (by positivity)

theorem bridge_strict (hq : 17/200 < q) (h : H1 q T) (hu : 0 < u) (s : Spacing) (hs : s ∈ interior) :
    bridgeMin q * Bzero u s < Bphi q T u s := by
  unfold Bzero Bphi
  rw [mul_comm (bridgeMin q), mul_assoc]
  exact mul_lt_mul_of_pos_left (sector_strict hq h s hs) (by positivity)

theorem non_upper (hq : 0 < q) (h : H1 q T) (s : Spacing) :
    Nphi q T s ≤ nonMax q * Nzero s := by
  have hm : emptyMax q ≤ poseMax q := by
    rw [emptyMax,poseMax,exp_le_exp]
    linarith [lens_nonneg hq zero_le_one]
  have hw := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (mass_range dangling s).2)
  have hsec := sector_upper hq h dangling_measurable (fun _ hx => hx.1) s
  unfold Nphi nonMax Nzero
  linarith [empty_upper hq s]

theorem crowded_legal (hq : 0 < q) (h : H1 q T) (hu : 0 < u) :
    legalWeights (Bphi q T u) (Nphi q T) := by
  have pos (s : Spacing) : 0 ≤ Bphi q T u s :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)
  have non (s : Spacing) : 0 < Nphi q T s :=
    add_pos_of_pos_of_nonneg (exp_pos _) (div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (by norm_num))
  have upper (s : Spacing) : Bphi q T u s ≤ u/4 * (mass bridgeSet s * poseMax q) :=
    mul_le_mul_of_nonneg_left (sector_upper hq h bridge_measurable bridge_allowed s) (by positivity)
  constructor
  · intro s
    refine ⟨pos s, ⟨fun hp => ?_, fun hs => ?_⟩,non s⟩
    · by_contra hs
      have hz := le_antisymm (le_of_not_gt (mt (mass_interior s).mp hs)) (mass_range _ _).1
      have hm := upper s
      rw [hz, zero_mul, mul_zero] at hm
      exact hp.not_ge hm
    · exact lt_of_lt_of_le (mul_pos (show 0 < bridgeMin q from exp_pos _)
        (((uncrowded_legal hu).1 s).2.1.mpr hs)) (bridge_weak hq h hu s)
  · intro ν hν
    have mb : Measurable (Bphi q T u) :=
      (sector_measurable bridge_measurable (factor_measurable h)).const_mul _
    have mn : Measurable (Nphi q T) :=
      (((lens_measurable q).comp measurable_subtypeVal).div_const 5).exp.add
        ((sector_measurable dangling_measurable (factor_measurable h)).div_const 4)
    constructor
    · apply Integrable.of_bound mb.aestronglyMeasurable (u/4*poseMax q)
      apply Filter.Eventually.of_forall
      intro s
      rw [Real.norm_eq_abs, abs_of_nonneg (pos s)]
      exact (upper s).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (exp_pos _).le (mass_range _ _).2) (by positivity))
    · apply Integrable.of_bound mn.aestronglyMeasurable (nonMax q*2)
      apply Filter.Eventually.of_forall
      intro s
      rw [Real.norm_eq_abs, abs_of_pos (non s)]
      refine (non_upper hq h s).trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · unfold Nzero
        linarith [(mass_range dangling s).2]
      · unfold nonMax emptyMax poseMax
        positivity

def envelope (q : ℝ) := 5 * exp (lens q (217/200)/5) / (4 + exp (2*(lens q 1/5)))

theorem envelope_eq (q : ℝ) : envelope q = bridgeMin q / nonMax q := by
  have a : bridgeMin q = emptyMax q * exp (lens q (217/200)/5) := by
    rw [bridgeMin, add_div, exp_add, emptyMax]
  have b : poseMax q = emptyMax q * exp (2*(lens q 1/5)) := by
    rw [poseMax, emptyMax, ← exp_add]
    congr 1
    ring
  rw [a, nonMax,b, mul_comm 4 (emptyMax q), ← mul_add, envelope]
  have hm : 0 < emptyMax q := exp_pos _
  field_simp

theorem all_law_bound (hq : 0 < q) (h : H1 q T) (hu : 0 < u)
    {ν : Measure Spacing} (hv : admissible ν) :
    envelope q ≤ ratio (Bzero u) Nzero (Bphi q T u) (Nphi q T) ν := by
  rw [envelope_eq]
  exact ratio_bound (uncrowded_legal hu) (crowded_legal hq h hu) hv
    (show 0 < bridgeMin q from exp_pos _) (bridge_weak hq h hu) (non_upper hq h)

def C (q : ℝ) (T : Pose → ℝ) (u : ℝ) :=
  sInf (values (Bzero u) Nzero (Bphi q T u) (Nphi q T))

theorem legal_example : admissible (pairLaw ⟨2, by norm_num⟩ (1/2)) :=
  pair_admissible _ two_in (by norm_num) (by norm_num)

theorem envelope_le_C (hq : 0 < q) (h : H1 q T) (hu : 0 < u) : envelope q ≤ C q T u := by
  unfold C
  refine le_csInf ?_ ?_
  · exact ⟨_,_,legal_example,rfl⟩
  rintro _ ⟨ν,hv,rfl⟩
  exact all_law_bound hq h hu hv

theorem large_C (hq : 1 ≤ q) (h : H1 q T) (hu : 0 < u) : 21/20 < C q T u :=
  lt_of_lt_of_le (size_margin hq) (envelope_le_C (by linarith) h hu)

theorem two_C (h : H1 2 T) (hu : 0 < u) : 23/20 < C 2 T u :=
  lt_of_lt_of_le size_two_margin (envelope_le_C (by norm_num) h hu)
end
end PHYS437.BridgeThreshold

