import ManyBridges
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Field

noncomputable section
open Filter Topology
namespace PHYS437.ManyBridges

/-- Three spatial axes each contribute one inverse square root. -/
def peak (d : ℝ) := 1 / (Real.sqrt d)^3

structure Four where
  all : ℝ → ℝ
  none : ℝ → ℝ
  prior : ℝ → ℝ
  last : ℝ → ℝ

def Four.omega (Z : Four) (x : ℝ) :=
  oddsRatio (Z.all x) (Z.none x) (Z.prior x) (Z.last x)

/-- Sector data before taking the ratio. A contains the earlier single-site
    masses and B the last single-site mass. x tends to infinity. -/
def Leading (Z : Four) (A B : ℝ → ℝ) (D E : ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < A x ∧ 0 < B x) ∧
  Tendsto (fun x => Z.all x / (A x * B x)) atTop (𝓝 (peak E)) ∧
  Tendsto Z.none atTop (𝓝 1) ∧
  Tendsto (fun x => Z.prior x / A x) atTop (𝓝 (peak D)) ∧
  Tendsto (fun x => Z.last x / B x) atTop (𝓝 1)

theorem peak_ratio {D E : ℝ} (hD : 0 < D) :
    peak E / peak D = (Real.sqrt (D / E))^3 := by
  rw [Real.sqrt_div hD.le, div_pow]
  unfold peak
  rw [div_div_div_comm, div_self one_ne_zero, one_div, inv_div]


theorem normalization_limit (Z : Four) (A B : ℝ → ℝ) (D E : ℝ)
    (hD : 0 < D) (hE : 0 < E) (H2 : Leading Z A B D E) :
    Tendsto Z.omega atTop (𝓝 ((Real.sqrt (D / E))^3)) ∧ 0 < D/E := by
  refine ⟨?_, div_pos hD hE⟩
  obtain ⟨h,ha,hn,hp,hl⟩ := H2
  have hd : 0 < peak D * 1 := by unfold peak; positivity
  have t := (ha.mul hn).div (hp.mul hl) hd.ne'
  rw [mul_one, mul_one, peak_ratio hD] at t
  apply t.congr'
  filter_upwards [h] with x hx
  obtain ⟨hax, hbx⟩ := hx
  simp only [Pi.div_apply, Four.omega, oddsRatio]
  rw [div_mul_eq_mul_div, div_mul_div_comm]
  exact div_div_div_cancel_right₀ (mul_ne_zero hax.ne' hbx.ne') _ _

theorem leading_example : Leading
    ⟨fun _ => peak (23/36), fun _ => 1, fun _ => peak (3/4), fun _ => 1⟩
    (fun _ => 1) (fun _ => 1) (3/4) (23/36) := by
  simp only [Leading, mul_one, div_one]
  exact ⟨Eventually.of_forall (fun _ => ⟨one_pos,one_pos⟩), tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

theorem adjacent_step {D E : ℝ} (_hD : 0 < D) (hE : 0 < E) (ρ : ℝ) :
    (E - ρ^2 * D) / E = 1 - ρ^2 / (E / D) := by
  field_simp


def det₂ (r : ℝ) := 1 - r^2
def det₃ (r s t : ℝ) := 1*(1-s*s) - r*(r-s*t) + t*(r*s-t)

theorem registered_ratios :
    det₂ (1/2) = 3/4 ∧ det₃ (1/2) (1/3) 0 = 23/36 ∧
    1 / det₂ (1/2) = 4/3 ∧ det₂ (1/2) / det₃ (1/2) (1/3) 0 = 27/23 := by
  norm_num [det₂, det₃]

theorem singular_union :
    det₃ 0 (1/Real.sqrt 2) (1/Real.sqrt 2) = 0 ∧
    ¬ (0 < det₃ 0 (1/Real.sqrt 2) (1/Real.sqrt 2)) := by
  have h : det₃ 0 (1/Real.sqrt 2) (1/Real.sqrt 2) = 0 := by
    unfold det₃
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith
  rw [h]
  simp

/-- Algebraic block-inverse correction using the Schur fraction d and
    the transformed covariance vector v. -/
theorem diagonal_correction {d : ℝ} (hd : 0 < d) (hle : d ≤ 1) (v : ℝ) :
    0 ≤ v^2/d ∧ 0 ≤ 1/d-1 ∧ (0 = v^2/d ∧ 0 = 1/d-1 ↔ v = 0 ∧ d = 1) := by
  refine ⟨by positivity, sub_nonneg.mpr ((le_div_iff₀ hd).2 (by simpa)), ?_⟩
  rw [eq_div_iff hd.ne', zero_mul, eq_comm (a := (0 : ℝ)), sq_eq_zero_iff,
    eq_comm (a := (0 : ℝ)), sub_eq_zero, div_eq_one_iff_eq hd.ne', eq_comm (a := (1 : ℝ))]

/-- Equal or proportionally scaled lengths. The scale t is sqrt X.
    The two baths have separately bounded errors, in a common domain. -/
def TwoTerm (F : ℝ → ℝ) (base a b C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t → 0 < t →
    |F t - (base + a/t^2 + b/t^3)| ≤ C/t^4

theorem eventual_gain (F G : ℝ → ℝ) (base a b c d C D t₀ : ℝ)
    (ha : a < c) (H3 : TwoTerm F base a b C t₀) (H4 : TwoTerm G base c d D t₀) :
    ∀ᶠ t in atTop, F t < G t := by
  filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop (1 : ℝ),
    eventually_gt_atTop ((|b-d| + |C+D|) / (c-a))] with t ht h1 h2
  have hp : 0 < t := by linarith
  have f := (abs_le.mp (H3 t ht hp)).2
  have g := (abs_le.mp (H4 t ht hp)).1
  have h := (div_lt_iff₀ (sub_pos.mpr ha)).mp h2
  have h' := mul_lt_mul_of_pos_right h hp
  have hb := mul_le_mul_of_nonneg_right (le_abs_self (b-d)) hp.le
  have hc := mul_le_mul_of_nonneg_left h1.le (abs_nonneg (C+D))
  have hcd := le_abs_self (C+D)
  have key : (b-d)*t + (C+D) < (c-a)*t^2 := by
    linarith
  calc
    F t ≤ base + a/t^2 + b/t^3 + C/t^4 := by linarith
    _ < base + c/t^2 + d/t^3 - D/t^4 := by
      field_simp
      linarith
    _ ≤ G t := by linarith

theorem two_term_example (a b base : ℝ) :
    TwoTerm (fun t => base + a/t^2 + b/t^3) base a b 0 0 := by
  intro t _ _
  simp

end PHYS437.ManyBridges

