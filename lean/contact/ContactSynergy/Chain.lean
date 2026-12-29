import ContactSynergy.Clamp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PHYS437.ContactSynergy
noncomputable section
open Real Filter Topology MeasureTheory Set

def closed (a : Cell) := a.near / (a.near + a.far)

theorem closed_bounds (a : Cell) : 0 < closed a ∧ closed a < 1 := by
  have hn := a.hn
  have hf := a.hf
  unfold closed
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem odds_from_probability (a : Cell) : closed a / (1-closed a) = odds a := by
  have hn := a.hn
  have hf := a.hf
  unfold closed odds
  field_simp
  rw [add_sub_cancel_left, div_self hf.ne']

def bridge (a : Cell) (B : ℝ) := B/(a.near+a.far)

theorem bridge_factor (a : Cell) (B : ℝ) :
    bridge a B = B/a.near * closed a := by
  have hn := a.hn
  unfold bridge closed
  field_simp

theorem open_complement (a b c d : Cell) :
    interaction a b c d =
    (d.near*a.near/(b.near*c.near)) * (b.far*c.far/(d.far*a.far)) := by
  simp only [interaction, odds, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A common radial density, omitting the common volume prefactor. -/
def radial (x s : ℝ) := s^2 * exp (-(3*s^2)/(2*x))

def C (W : ℝ → ℝ) (x : ℝ) := ∫ s in Icc (1:ℝ) 2.085, radial x s * W s
def U (W : ℝ → ℝ) (x : ℝ) := ∫ s in Ioi (2.085:ℝ), radial x s * W s
def I (W : ℝ → ℝ) := ∫ s in Icc (1:ℝ) 2.085, s^2 * W s
def scale (x : ℝ) := (3/x : ℝ) ^ (3/2 : ℝ) * √(2/Real.pi)

def closureOdds (W : ℝ → ℝ) (x : ℝ) := C W x / U W x

def chainInteraction (a b c d : ℝ → ℝ) (x : ℝ) :=
  closureOdds d x * closureOdds a x / (closureOdds b x * closureOdds c x)

/-- Outstanding analytic step for a single, far-normalized Gaussian cell. -/
def H1 (W : ℝ → ℝ) : Prop :=
  Tendsto (C W) atTop (𝓝 (I W)) ∧
  Tendsto (fun x => U W x * scale x) atTop (𝓝 1)

theorem scaled_odds {W : ℝ → ℝ} (h : H1 W) :
    Tendsto (fun x => closureOdds W x / scale x) atTop (𝓝 (I W)) := by
  have ht := h.1.div h.2 one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  exact Eventually.of_forall fun x => (div_div (C W x) (U W x) (scale x)).symm

theorem rare_limit {a b c d : ℝ → ℝ}
    (ha : H1 a) (hb : H1 b) (hc : H1 c) (hd : H1 d)
    (ib : 0 < I b) (ic : 0 < I c) :
    Tendsto (chainInteraction a b c d) atTop (𝓝 (I d * I a / (I b * I c))) := by
  have h := ((scaled_odds hd).mul (scaled_odds ha)).div
    ((scaled_odds hb).mul (scaled_odds hc)) (mul_pos ib ic).ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp : 0 < scale x := by unfold scale; positivity
  change (closureOdds d x / scale x * (closureOdds a x / scale x)) /
    (closureOdds b x / scale x * (closureOdds c x / scale x)) = _
  unfold chainInteraction
  field_simp

def localWeight (E D B : ℝ → ℝ) (w u F : ℝ) (s : ℝ) :=
  E s * (1+w*(D s + u*B s))/(1+w*F)

theorem normalized_tail {E D B : ℝ → ℝ} {w u F s : ℝ} (hw : 0 ≤ w) (hf : 0 ≤ F)
    (he : E s = 1) (hd : D s = F) (hb : B s = 0) :
    localWeight E D B w u F s = 1 := by
  have h : 0 < 1+w*F := by positivity
  simp [localWeight, he, hd, hb, h.ne']

end
end PHYS437.ContactSynergy
