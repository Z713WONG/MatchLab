import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PHYS437.ContactSynergy
noncomputable section
open Real Filter Topology

structure Cell where
  near : ℝ
  far : ℝ
  hn : 0 < near
  hf : 0 < far

def odds (a : Cell) := a.near / a.far

theorem odds_pos (a : Cell) : 0 < odds a := div_pos a.hn a.hf

def interaction (a b c d : Cell) := odds d * odds a / (odds b * odds c)

theorem mixed_log (a b c d : Cell) :
    log (interaction a b c d) =
      (log (odds d) - log (odds c)) - (log (odds b) - log (odds a)) := by
  have ha := odds_pos a
  have hb := odds_pos b
  have hc := odds_pos c
  have hd := odds_pos d
  rw [interaction, log_div (by positivity) (by positivity),
    log_mul hd.ne' ha.ne', log_mul hb.ne' hc.ne']
  ring

/-- Empty plus dangling plus captured weights. The far clamp has no capture. -/
def clamp (E w D B F : ℝ) (hE : 0 < E) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hF : 0 ≤ F) : Cell :=
  ⟨E + E*w*D + E*w*B, 1 + w*F, by positivity, by positivity⟩

def gamma (w J S F r : ℝ) := (1+w)/(1+w*J) * ((1+r*w*S)/(1+r*w*F))

theorem clamp_identity {E w D B D' B' F r : ℝ}
    (hE : 0 < E) (hw : 0 ≤ w) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hd : 0 ≤ D') (hb : 0 ≤ B') (hf : 0 ≤ F) (hr : 0 ≤ r) :
    interaction ⟨1,1,one_pos,one_pos⟩ ⟨E,1,hE,one_pos⟩
      (clamp 1 w D B 1 one_pos hw hD hB zero_le_one)
      (clamp E (r*w) D' B' F hE (mul_nonneg hr hw) hd hb hf) =
    gamma w (D+B) (D'+B') F r := by
  simp only [interaction, odds, clamp, gamma]
  field_simp
  ring

def slope (w J S F : ℝ) := (1+w)*S - (1+w*J)*F

theorem deviation {w J S F r : ℝ} (hw : 0 ≤ w) (hj : 0 ≤ J) (hf : 0 ≤ F)
    (hr : 0 ≤ r) :
    gamma w J S F r - 1 =
      w * (r * slope w J S F - (J-1)) / ((1+w*J)*(1+r*w*F)) := by
  unfold gamma slope
  field_simp
  ring

theorem neutral_iff {w J S F r : ℝ} (hw : 0 ≤ w) (hj : 0 ≤ J) (hf : 0 ≤ F)
    (hr : 0 ≤ r) :
    gamma w J S F r = 1 ↔
      w = 0 ∨ (slope w J S F = 0 ∧ J = 1) ∨
      (slope w J S F ≠ 0 ∧ r = (J-1) / slope w J S F) := by
  rw [← sub_eq_zero, deviation hw hj hf hr, div_eq_zero_iff, or_iff_left (by positivity),
    mul_eq_zero, sub_eq_zero]
  by_cases h : slope w J S F = 0
  · simp [h, eq_comm (a := (0:ℝ)) (b := J-1), sub_eq_zero]
  · simp [h, eq_div_iff h]

theorem sensitivity {w J S F r t : ℝ} (hw : 0 ≤ w) (hj : 0 ≤ J) (hf : 0 ≤ F)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    gamma w J S F t - gamma w J S F r =
    (1+w)/(1+w*J) * (w*(t-r)*(S-F)/((1+t*w*F)*(1+r*w*F))) := by
  unfold gamma
  field_simp
  ring

theorem transparent (w J : ℝ) (hw : 0 ≤ w) (hj : 0 ≤ J) : gamma w J J 1 1 = 1 := by
  unfold gamma
  field_simp

theorem saturated_reservoir {w J S F : ℝ} (hw : 0 < w) (hf : 0 < F) :
    Tendsto (gamma w J S F) atTop (𝓝 ((1+w)/(1+w*J)*(S/F))) := by
  have h : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h' := (h.add_const (w*S)).div (h.add_const (w*F)) (by positivity)
  have he : (0+w*S)/(0+w*F) = S/F := by field_simp; ring
  rw [he] at h'
  apply (h'.const_mul ((1+w)/(1+w*J))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change _ * ((r⁻¹+w*S)/(r⁻¹+w*F)) = _
  unfold gamma
  field_simp

end
end PHYS437.ContactSynergy
