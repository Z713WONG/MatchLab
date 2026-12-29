import ContactSynergy.Clamp

namespace PHYS437.ContactSynergy
noncomputable section
open Real Filter Topology

def angularEdge (s : ℝ) := (s^2 + 1.490775)/(2.8*s)
def angularMass (s : ℝ) := max 0 (min 1 (s/2) - angularEdge s) / 2

theorem capture_window {s : ℝ} (hs : 1 ≤ s) :
    0 < angularMass s ↔ √3.7269375 < s ∧ s < 2.085 := by
  have hp : 0 < s := by linarith
  have h1 : angularEdge s < 1 ↔ s < 2.085 := by
    rw [angularEdge, div_lt_iff₀ (by positivity)]
    constructor
    · intro h
      by_contra! hc
      nlinarith [mul_nonneg (show 0 ≤ s - 0.715 by linarith)
        (show 0 ≤ s - 2.085 by linarith)]
    · intro h
      nlinarith [mul_pos (show 0 < s - 0.715 by linarith)
        (show 0 < 2.085 - s by linarith)]
  have h2 : angularEdge s < s/2 ↔ √3.7269375 < s := by
    rw [angularEdge, div_lt_iff₀ (by positivity), Real.sqrt_lt (by norm_num) hp.le]
    constructor <;> intro h <;> linarith
  rw [angularMass, lt_div_iff₀ (by norm_num), zero_mul, lt_max_iff, lt_self_iff_false,
    false_or, sub_pos, lt_min_iff, h1, h2, and_comm]

theorem no_capture {s : ℝ} (hs : 1 ≤ s) (h : s ≤ √3.7269375 ∨ 2.085 ≤ s) :
    angularMass s = 0 := by
  have he : ¬ 0 < angularMass s := by
    rw [capture_window hs]
    exact fun ⟨a,b⟩ => h.elim (not_le.mpr a) (not_le.mpr b)
  exact le_antisymm (le_of_not_gt he) (div_nonneg (le_max_left _ _) (by norm_num))

theorem clamp_mass : angularMass 2 = 0.0546125 / 5.6 := by
  norm_num [angularMass, angularEdge]

def occupied (p J V F : ℝ) :=
  (1-p+p*V)/((1-p+p*J)*(1-p+p*F))

def threshold (J V F : ℝ) := ((J-V)/(1-F)-1)/(J-1)

theorem activity_to_occupation {p J S F r : ℝ} (hp : 0 ≤ p) (hu : p < 1)
    (hj : 0 ≤ J) (hf : 0 ≤ F) (hr : 0 ≤ r) :
    gamma (p/(1-p)) J S F r = occupied p J (r*S) (r*F) := by
  have h1 := sub_pos.mpr hu
  unfold gamma occupied
  field_simp
  ring

theorem occupation_deviation {p J V F : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hj : 1 < J) (hf : 0 < F) (hl : F < 1) :
    occupied p J V F - 1 =
    p*(J-1)*(1-F) / ((1-p+p*J)*(1-p+p*F)) * (p-threshold J V F) := by
  have h1 := sub_nonneg.mpr hu
  have h2 := sub_pos.mpr hj
  have h3 := sub_pos.mpr hl
  have h4 : 0 < J := by linarith
  unfold occupied threshold
  field_simp
  ring

theorem occupation_sign {p J V F : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hj : 1 < J) (hf : 0 < F) (hl : F < 1) :
    (1 < occupied p J V F ↔ threshold J V F < p) ∧
    (occupied p J V F = 1 ↔ p = threshold J V F) ∧
    (occupied p J V F < 1 ↔ p < threshold J V F) := by
  have h1 := sub_nonneg.mpr hu
  have h2 := sub_pos.mpr hj
  have h3 := sub_pos.mpr hl
  have h4 : 0 < J := by linarith
  have c : 0 < p*(J-1)*(1-F)/((1-p+p*J)*(1-p+p*F)) := by positivity
  have e := occupation_deviation (V:=V) hp hu hj hf hl
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, e, mul_pos_iff_of_pos_left c, sub_pos]
  · rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right c.ne', sub_eq_zero]
  · rw [← sub_neg, e, ← sub_neg (a := p) (b := threshold J V F)]
    constructor
    · intro h
      by_contra! he
      exact (not_le.mpr h) (mul_nonneg c.le he)
    · exact mul_neg_of_pos_of_neg c

theorem endpoints {J V F : ℝ} (hj : 0 < J) (hf : 0 < F) :
    occupied 0 J V F = 1 ∧ (1 < occupied 1 J V F ↔ J*F < V) := by
  simp [occupied, one_lt_div (mul_pos hj hf)]

theorem free_plateau {w J φ : ℝ} (hw : 0 < w) (hj : 1 < J) (hφ : 0 < φ) :
    1 < gamma w J (J * exp φ) (exp φ) 1 := by
  have hJ : 0 < J := by linarith
  rw [← sub_pos, deviation hw.le hJ.le (exp_pos _).le zero_le_one]
  apply div_pos _ (by positivity)
  apply mul_pos hw
  have h : 1 < exp φ := Real.one_lt_exp_iff.mpr hφ
  unfold slope
  linarith [mul_pos (sub_pos.mpr hj) (sub_pos.mpr h)]

end
end PHYS437.ContactSynergy
