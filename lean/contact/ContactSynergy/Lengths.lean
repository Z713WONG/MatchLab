import ContactSynergy.Chain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace PHYS437.ContactSynergy
open Real Filter Topology
noncomputable section

/-- Remote-normalized closed coefficients with the activity and energy
already included in the two occupied sectors. -/
structure Sectors where
  empty : ℝ
  dangling : ℝ
  captured : ℝ
  remote : ℝ
  he : 0 < empty
  hd : 0 ≤ dangling
  hb : 0 < captured
  hr : 0 < remote

def protein (a : Sectors) := (a.empty+a.dangling+a.captured)/a.remote
def kappa (a : Sectors) := a.captured/a.remote
def conditional (a : Sectors) := kappa a / protein a
def loopRatio (a b : Sectors) := protein b * a.empty / (b.empty * protein a)
def lengthB (a b : Sectors) := (kappa b / kappa a) ^ (2/3 : ℝ)
def lengthH (φ G : ℝ) := exp (φ*G/2.2)

theorem protein_pos (a : Sectors) : 0 < protein a :=
  div_pos (add_pos (add_pos_of_pos_of_nonneg a.he a.hd) a.hb) a.hr

theorem kappa_pos (a : Sectors) : 0 < kappa a := div_pos a.hb a.hr

theorem coefficient_product (a b : Sectors) :
    kappa b / kappa a =
    loopRatio a b * (b.empty / a.empty) * (conditional b / conditional a) := by
  have p := protein_pos a
  have q := protein_pos b
  have x := a.he
  have y := b.he
  unfold loopRatio conditional
  field_simp

theorem length_product (a b : Sectors) :
    lengthB a b ^ (3/2 : ℝ) =
    loopRatio a b * (b.empty / a.empty) * (conditional b / conditional a) := by
  rw [← coefficient_product, lengthB, ← Real.rpow_mul
    (div_pos (kappa_pos b) (kappa_pos a)).le]
  norm_num

theorem capture_only (a b : Sectors) :
    lengthB a b = ((b.captured/a.captured)*(a.remote/b.remote)) ^ (2/3 : ℝ) := by
  unfold lengthB kappa
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem threshold_length {x y u β φ G : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₀ : 2.2 * log x + β - 2*u = 0)
    (hφ : 2.2 * log y + β - 2*u - φ*G = 0) :
    y/x = lengthH φ G := by
  have he : log (y/x) = φ*G/2.2 := by
    rw [Real.log_div hy.ne' hx.ne', eq_div_iff (by norm_num)]
    linarith
  rw [lengthH, ← he, Real.exp_log (div_pos hy hx)]

theorem zero_loading (a : Sectors) (G : ℝ) :
    lengthB a a = 1 ∧ lengthH 0 G = 1 := by
  simp [lengthB, lengthH, (kappa_pos a).ne']

/-- Equal nonzero probabilities on any two diverging branches. -/
theorem matched_branch (a b : Sectors) (x y P Q : ℝ → ℝ) {A : ℝ} (ha : 0 < A)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hp : Tendsto (fun t => t ^ (3/2 : ℝ)*P t) atTop (𝓝 (A*kappa a)))
    (hq : Tendsto (fun t => t ^ (3/2 : ℝ)*Q t) atTop (𝓝 (A*kappa b)))
    (he : ∀ᶠ t in atTop, P (x t) = Q (y t) ∧ 0 < P (x t)) :
    Tendsto (fun t => y t / x t) atTop (𝓝 (lengthB a b)) := by
  have h := (hq.comp hy).div (hp.comp hx) (mul_pos ha (kappa_pos a)).ne'
  rw [mul_div_mul_left _ _ ha.ne'] at h
  apply (h.rpow_const (Or.inl (div_pos (kappa_pos b) (kappa_pos a)).ne')).congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    hy.eventually (eventually_gt_atTop 0), he] with t xt yt et
  change ((y t ^ (3/2:ℝ) * Q (y t)) / (x t ^ (3/2:ℝ) * P (x t))) ^ (2/3:ℝ) = _
  rw [← et.1, mul_div_mul_right _ _ et.2.ne', ← Real.div_rpow yt.le xt.le,
    ← Real.rpow_mul (div_pos yt xt).le]
  norm_num

end
end PHYS437.ContactSynergy
