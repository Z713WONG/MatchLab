import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PHYS437.ExclusionGeometry

def balance (A G φ : ℝ) := A - φ*G

theorem threshold {A G φ : ℝ} (hg : 0 < G) :
    (balance A G φ = 0 ↔ φ = A/G) ∧
    (balance A G φ ≤ 0 ↔ A/G ≤ φ) ∧ (balance A G φ < 0 ↔ A/G < φ) := by
  unfold balance
  rw [eq_div_iff hg.ne', div_le_iff₀ hg, div_lt_iff₀ hg]
  constructor
  · constructor <;> intro h <;> linarith
  exact ⟨sub_nonpos, sub_neg⟩

theorem onset_zero {A G : ℝ} (ha : A ≤ 0) (hg : 0 ≤ G) :
    IsLeast {φ : ℝ | 0 ≤ φ ∧ balance A G φ ≤ 0} 0 ∧
      ∀ φ : ℝ, 0 ≤ φ → balance A G φ ≤ 0 := by
  exact ⟨⟨⟨le_rfl, by simpa [balance] using ha⟩, fun _ h => h.1⟩,
    fun _ h => sub_nonpos.mpr (ha.trans (mul_nonneg h hg))⟩

theorem no_gain (A φ : ℝ) : balance A 0 φ = A := by simp [balance]

theorem loading_cap {A G M : ℝ} (ha : 0 < A) (hg : 0 < G) :
    ((∃ φ ∈ Set.Icc 0 M, balance A G φ = 0) ↔ A/G ≤ M) ∧
    ((∃ φ ∈ Set.Icc 0 M, balance A G φ < 0) ↔ A/G < M) := by
  have h := div_pos ha hg
  refine ⟨⟨?_,fun e => ⟨A/G, ⟨h.le,e⟩,(threshold hg).1.mpr rfl⟩⟩,
    ⟨?_,fun e => ⟨M,⟨h.le.trans e.le,le_rfl⟩,(threshold hg).2.2.mpr e⟩⟩⟩
  · rintro ⟨φ,hφ,e⟩
    exact ((threshold hg).1.mp e) ▸ hφ.2
  · rintro ⟨φ,hφ,e⟩
    exact ((threshold hg).2.2.mp e).trans_le hφ.2

theorem reciprocal {A G L U : ℝ} (ha : 0 < A) (hl : 0 < L) (lg : L ≤ G) (gu : G ≤ U) :
    A/U ≤ A/G ∧ A/G ≤ A/L ∧ (A/G = A/L ↔ G = L) ∧ (A/G = A/U ↔ G = U) := by
  have hg := hl.trans_le lg
  have hu := hg.trans_le gu
  refine ⟨div_le_div_of_nonneg_left ha.le hg gu, div_le_div_of_nonneg_left ha.le hl lg, ?_, ?_⟩
  · rw [div_eq_div_iff hg.ne' hl.ne', mul_right_inj' ha.ne', eq_comm]
  · rw [div_eq_div_iff hg.ne' hu.ne', mul_right_inj' ha.ne', eq_comm]

def reference := 6.6 * Real.log (10^4) + 10.5 - 69.2

set_option maxHeartbeats 2500000 in
theorem log_two :
    0.693147180559945309 < Real.log 2 ∧ Real.log 2 < 0.693147180559945310 := by
  have x := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)/3| < 1 by norm_num) 42)
  have y := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (show |(-1:ℝ)/3| < 1 by norm_num) 42)
  have e := Real.log_div (show (1:ℝ) - -1/3 ≠ 0 by norm_num) (show (1:ℝ)-1/3 ≠ 0 by norm_num)
  norm_num [Finset.sum_range_succ] at x y e
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem log_quarter :
    0.223143551314209755 < Real.log (5/4) ∧ Real.log (5/4) < 0.223143551314209756 := by
  have x := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)/9| < 1 by norm_num) 21)
  have y := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (show |(-1:ℝ)/9| < 1 by norm_num) 21)
  have e := Real.log_div (show (1:ℝ) - -1/9 ≠ 0 by norm_num) (show (1:ℝ)-1/9 ≠ 0 by norm_num)
  norm_num [Finset.sum_range_succ] at x y e
  constructor <;> linarith

theorem reference_enclosure :
    2.088246455042805 < reference ∧ reference < 2.088246455042807 := by
  have e : Real.log 10 = 3*Real.log 2 + Real.log (5/4) := by
    rw [show (10:ℝ) = 2^3*(5/4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  unfold reference
  rw [Real.log_pow, e]
  norm_num
  constructor <;> linarith [log_two, log_quarter]

theorem threshold_enclosure :
    0.50624156485886 < reference / (33/8) ∧ reference / (33/8) < 0.50624156485887 ∧
    0.6960821515 < reference / 3 ∧ reference / 3 < 0.6960821525 ∧
    0.7373751605 < reference / (354/125) ∧ reference / (354/125) < 0.7373751615 ∧
    0.9887530555 < reference / (264/125) ∧ reference / (264/125) < 0.9887530565 := by
  obtain ⟨h,k⟩ := reference_enclosure
  repeat' first | constructor | linarith

end PHYS437.ExclusionGeometry
