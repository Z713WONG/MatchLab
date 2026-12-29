import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace PHYS437.ShieldingAndClusters
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

variable {α : Type} [MeasurableSpace α]

/-- g denotes accessible volume change divided by the reservoir particle volume.
The finite measure includes the state mask and all uncrowded weights. -/
def partition (μ : Measure α) (g : α → ℝ) (t : ℝ) := ∫ x, Real.exp (t * g x) ∂μ

def average (μ : Measure α) (g : α → ℝ) := (∫ x, g x ∂μ) / μ.real univ

theorem log_partition_deriv (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ)
    (hm : Measurable g) {K : ℝ} (hb : ∀ x, |g x| ≤ K) (hp : 0 < μ.real univ) :
    HasDerivAt (fun t => Real.log (partition μ g t)) (average μ g) 0 := by
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => Real.exp (t * g x)) (F' := fun t x => Real.exp (t * g x) * g x)
    (bound := fun _ => Real.exp K * K) (x₀ := 0)
    (s := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => ((measurable_const.mul hm).exp).aestronglyMeasurable)
    (by simp)
    (((measurable_const.mul hm).exp.mul hm).aestronglyMeasurable)
    (ae_of_all μ fun x t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have htg : t * g x ≤ K := calc
        _ ≤ |t * g x| := le_abs_self _
        _ = |t| * |g x| := abs_mul _ _
        _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
        _ ≤ K := by simpa using hb x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr htg) (hb x) (abs_nonneg _) (Real.exp_pos _).le)
    (integrable_const _)
    (ae_of_all μ fun x t _ => by simpa using ((hasDerivAt_id' t).mul_const (g x)).exp)
  have h : HasDerivAt (partition μ g) (∫ x, g x ∂μ) 0 := by
    have H := d.2
    simp only [zero_mul, Real.exp_zero, one_mul] at H
    exact H
  have hz : partition μ g 0 = μ.real univ := by simp [partition, integral_const]
  simpa only [hz, average] using h.log (by rw [hz]; exact hp.ne')

inductive State | adjacent | separated
inductive Control | host | transparent | full
open State Control

structure Poses (α : Type) [MeasurableSpace α] where
  law : Measure α
  hostMask : State → Set α
  partnerMask : State → Set α
  coreOnly : State → α → ℝ
  withHost : State → α → ℝ
  withBoth : State → α → ℝ

def admitted (p : Poses α) (k : Control) (s : State) : Measure α :=
  p.law.restrict (match k with
    | host => p.hostMask s
    | _ => p.hostMask s ∩ p.partnerMask s)

def gain (p : Poses α) (k : Control) (s : State) : α → ℝ :=
  match k with
  | full => p.withBoth s
  | _ => p.withHost s

def slope (p : Poses α) (k : Control) :=
  average (admitted p k adjacent) (gain p k adjacent) -
  average (admitted p k separated) (gain p k separated)

def coreSlope (p : Poses α) (k : Control) :=
  average (admitted p k adjacent) (p.coreOnly adjacent) -
  average (admitted p k separated) (p.coreOnly separated)

theorem odds_deriv (p : Poses α) [IsFiniteMeasure p.law] (k : Control)
    (hm : ∀ s, Measurable (gain p k s)) {K : ℝ} (hb : ∀ s x, |gain p k s x| ≤ K)
    (hp : ∀ s, 0 < (admitted p k s).real univ) :
    HasDerivAt (fun t =>
      Real.log (partition (admitted p k adjacent) (gain p k adjacent) t) -
      Real.log (partition (admitted p k separated) (gain p k separated) t)) (slope p k) 0 := by
  have d (s : State) := by
    letI : IsFiniteMeasure (admitted p k s) := by unfold admitted; infer_instance
    exact log_partition_deriv (admitted p k s) _ (hm s) (hb s) (hp s)
  exact (d adjacent).sub (d separated)

theorem attribution (p : Poses α) :
    slope p full - slope p host =
      (slope p transparent - slope p host) + (slope p full - slope p transparent) ∧
    coreSlope p transparent = coreSlope p full ∧
    (slope p full - coreSlope p full) - (slope p host - coreSlope p host) =
      (slope p full - slope p host) - (coreSlope p transparent - coreSlope p host) := by
  refine ⟨by ring, rfl, ?_⟩
  change _ = _ - (coreSlope p full - _)
  ring

/-- u is the projection of the unit radial direction toward the second axis.
z is the arbitrary axial offset to a partner bead. -/
def distanceSq (D u z r : ℝ) := D^2 - 2*D*r*u + r^2 + z^2

def clear (D u z : ℝ) : Prop :=
  1 < distanceSq D u z 1 ∧
  (0.685 : ℝ)^2 < distanceSq D u z 0.6 ∧
  (0.685 : ℝ)^2 < distanceSq D u z 1.4

theorem all_clear (u z : ℝ) (hu : u ≤ 1) : clear 2.2 u z := by
  unfold clear distanceSq
  constructor
  · linarith [sq_nonneg z]
  constructor <;> linarith [sq_nonneg z]

/-- The two indices range over cores and all partner beads, including images. -/
def partner (D : ℝ) (u : State → α → Bool → ℝ) (z : State → α → Bool → ℤ → ℝ)
    (s : State) : Set α := {x | ∀ i j, clear D (u s x i) (z s x i j)}

theorem transparent_eq_host (p : Poses α) (u : State → α → Bool → ℝ)
    (z : State → α → Bool → ℤ → ℝ) (hu : ∀ s x i, u s x i ≤ 1)
    (hp : p.partnerMask = partner 2.2 u z) :
    (∀ s, admitted p transparent s = admitted p host s) ∧
    slope p transparent = slope p host ∧ coreSlope p transparent = coreSlope p host := by
  have eq (s : State) : p.partnerMask s = univ := by
    rw [hp]
    exact Set.eq_univ_of_forall fun x i j => all_clear _ _ (hu s x i)
  have hm (s : State) : admitted p transparent s = admitted p host s := by simp [admitted, eq]
  exact ⟨hm, by simp [slope, hm, gain], by simp [coreSlope, hm]⟩
end
end PHYS437.ShieldingAndClusters
