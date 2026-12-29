import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import BridgeThreshold.Geometry

open MeasureTheory Set
namespace PHYS437.BridgeThreshold
noncomputable section

theorem capture_volume_pos_iff (s : ℝ) (hs : 1 ≤ s) :
    0 < volume {μ : ℝ | captured s μ} ↔ window s := by
  constructor
  · intro hp
    by_contra hw
    have h : Set.Subsingleton {μ : ℝ | captured s μ} :=
      fun μ hm ν hn => singleton_outside s μ ν hs hw hm hn
    exact hp.ne' (h.measure_zero volume)
  · intro hw
    obtain ⟨x,y,hx,hy,hlt⟩ := (capture_nontrivial s hs).mpr hw
    have sub : Icc x y ⊆ {μ : ℝ | captured s μ} := by
      intro t ht
      have hu := (capture_iff s x hs).mp hx
      have hv := (capture_iff s y hs).mp hy
      have hp : 0 ≤ 112000*s := by linarith
      have a : polar s x ≤ polar s t := mul_le_mul_of_nonneg_left ht.1 hp
      have b : polar s t ≤ polar s y := mul_le_mul_of_nonneg_left ht.2 hp
      exact (capture_iff s t hs).mpr ⟨hu.1.trans a, b.trans hv.2.1, b.trans hv.2.2⟩
    apply lt_of_lt_of_le _ (measure_mono sub)
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hlt

def orient : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

theorem orient_prob : IsProbabilityMeasure orient := by
  constructor
  rw [orient, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
    univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem orient_capture (s : ℝ) (hs : 1 ≤ s) :
    0 < orient {μ : ℝ | captured s μ} ↔ s ∈ Ioo (Real.sqrt (59631/16000)) (417/200) := by
  have sub : {μ : ℝ | captured s μ} ⊆ Icc (-1 : ℝ) 1 := fun _ h => ⟨h.1,h.2.1⟩
  rw [orient, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
    inter_eq_self_of_subset_left sub, ENNReal.mul_pos_iff, mem_Ioo, Real.sqrt_lt' (by linarith)]
  have hp : 0 < (2 : ENNReal)⁻¹ := by norm_num
  rw [and_iff_right hp, capture_volume_pos_iff s hs]
  unfold window
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith

abbrev Spacing := ↥(Ici (1 : ℝ))
def interior : Set Spacing := {s | window s.val}
def contact : Spacing := ⟨1, by norm_num⟩
def admissible (ν : Measure Spacing) : Prop := IsProbabilityMeasure ν ∧ 0 < ν interior

theorem contact_out : contact ∉ interior := by
  norm_num [contact, interior, window]

theorem two_in : (⟨2, by norm_num⟩ : Spacing) ∈ interior := by
  norm_num [interior, window]

def pairLaw (s : Spacing) (ε : ℝ) : Measure Spacing :=
  ENNReal.ofReal (1-ε) • Measure.dirac contact + ENNReal.ofReal ε • Measure.dirac s

theorem pair_admissible (s : Spacing) (hs : s ∈ interior) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    admissible (pairLaw s ε) := by
  constructor
  · constructor
    simp only [pairLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) he.le, sub_add_cancel, ENNReal.ofReal_one]
  · rw [pairLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem hs, mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr he) (le_add_self)

theorem integral_pair (s : Spacing) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) (f : Spacing → ℝ) :
    ∫ x, f x ∂(pairLaw s ε) = (1-ε)*f contact + ε*f s := by
  have h (x : Spacing) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  rw [pairLaw, integral_add_measure ((h _).smul_measure ENNReal.ofReal_ne_top)
    ((h _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal he.le]
  rfl
end
end PHYS437.BridgeThreshold


