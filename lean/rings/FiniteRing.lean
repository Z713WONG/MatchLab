import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Measure.Dirac.Basic

noncomputable section
namespace PHYS437.RingOptimization

abbrev PairWord := ℤ → Bool × Bool

def shift (k : ℤ) (x : PairWord) : PairWord := fun i => x (k + i)

variable {n : ℕ} [NeZero n]

def liftPair (x : ZMod n → Bool × Bool) (a : ZMod n) : PairWord :=
  fun i => x (a + i)

def orbit (x : ZMod n → Bool × Bool) (F : PairWord → ℝ) : ℝ :=
  (∑ a, F (liftPair x a)) / n

theorem orbit_one (x : ZMod n → Bool × Bool) : orbit x (fun _ => 1) = 1 := by
  have hn : n ≠ 0 := NeZero.ne n
  simp [orbit, ZMod.card, hn]

theorem periodic_shift (x : ZMod n → Bool × Bool) (F : PairWord → ℝ) (k : ℤ) :
    orbit x (fun y => F (shift k y)) = orbit x F := by
  have h (a : ZMod n) : shift k (liftPair x a) = liftPair x (a + k) := by
    funext i
    simp [shift, liftPair, add_assoc]
  simp only [orbit, h]
  exact congrArg (fun z : ℝ => z / n) (Equiv.sum_comp (Equiv.addRight (k : ZMod n))
    (fun a => F (liftPair x a)))

/-- Edge i goes from i to i+1. The empty matching is included. -/
def mass (w : ZMod n → ℝ) (m : ZMod n → Bool) : ℝ := by
  classical
  exact if ∀ i, m i = true → m (i + 1) = false then
    ∏ i, if m i then w i else 1 else 0

def Z (w : ZMod n → ℝ) := ∑ m, mass w m

def edge (w : ZMod n → ℝ) (i : ZMod n) :=
  (∑ m, if m i then mass w m else 0) / Z w

def free (w : ZMod n → ℝ) (i : ZMod n) :=
  (∑ m, if m (i-1) || m i then 0 else mass w m) / Z w

theorem mass_nonneg {w : ZMod n → ℝ} (hw : ∀ i, 0 ≤ w i) (m : ZMod n → Bool) :
    0 ≤ mass w m := by
  unfold mass
  split
  · exact Finset.prod_nonneg fun i _ => by split <;> simp [hw]
  · exact le_rfl

theorem Z_pos {w : ZMod n → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 < Z w := by
  apply Finset.sum_pos' (fun m _ => mass_nonneg hw m)
  exact ⟨fun _ => false, Finset.mem_univ _, by simp [mass]⟩

theorem normalized {w : ZMod n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ZMod n) :
    edge w (i-1) + edge w i + free w i = 1 := by
  unfold edge free
  rw [← add_div, ← add_div, div_eq_iff (Z_pos hw).ne', one_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  cases hl : m (i-1) <;> cases hr : m i <;> simp
  unfold mass
  split
  · rename_i h
    have he := h (i-1) hl
    simp [hr] at he
  · rfl

def tv (l r f L R F : ℝ) := (|l-L| + |r-R| + |f-F|) / 2

theorem tv_zero_sum (a b c : ℝ) (h : a + b + c = 0) :
    (|a| + |b| + |c|) / 2 = max |a| (max |b| |c|) := by
  have hs : ∀ x : ℝ, |x| = x ∨ |x| = -x := fun x =>
    (le_total 0 x).imp abs_of_nonneg abs_of_nonpos
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases hs a with a1|a1 <;> rcases hs b with b1|b1 <;>
    rcases hs c with c1|c1 <;> rw [max_def, max_def] <;> split_ifs <;> linarith

theorem labeled_tv {w z : ZMod n → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (i : ZMod n) :
    tv (edge w (i-1)) (edge w i) (free w i) (edge z (i-1)) (edge z i) (free z i) =
    max |edge w (i-1) - edge z (i-1)| (max |edge w i - edge z i| |free w i - free z i|) :=
  tv_zero_sum _ _ _ (by linarith [normalized hw i, normalized hz i])

open MeasureTheory
open scoped ENNReal

/-- Assign equal mass to each starting index, retaining repeated rotations. -/
def ringLaw (x : ZMod n → Bool × Bool) : Measure PairWord :=
  (n : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac (liftPair x a)

theorem ringLaw_probability (x : ZMod n → Bool × Bool) : IsProbabilityMeasure (ringLaw x) := by
  constructor
  rw [ringLaw, smul_apply, sum_apply]
  have hn : n ≠ 0 := NeZero.ne n
  simpa [smul_eq_mul, ZMod.card] using
    ENNReal.inv_mul_cancel (a := (n : ℝ≥0∞)) (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

theorem ringLaw_invariant (x : ZMod n → Bool × Bool) (k : ℤ) (s : Set PairWord) :
    ringLaw x (shift k ⁻¹' s) = ringLaw x s := by
  have h (a : ZMod n) : shift k (liftPair x a) = liftPair x (a + k) := by
    funext i
    simp [shift, liftPair, add_assoc]
  have eq (a : ZMod n) : Measure.dirac (liftPair x a) (shift k ⁻¹' s) =
      Measure.dirac (liftPair x (a+k)) s := by
    classical
    simp only [Measure.dirac_apply, Set.indicator, Set.mem_preimage, h, Pi.one_apply]
  simp only [ringLaw, smul_apply, sum_apply, eq]
  exact congrArg (fun z : ℝ≥0∞ => (n : ℝ≥0∞)⁻¹ • z)
    (Equiv.sum_comp (Equiv.addRight (k : ZMod n)) (fun a => Measure.dirac (liftPair x a) s))

theorem probabilities_nonneg {w : ZMod n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ZMod n) :
    0 ≤ edge w i ∧ 0 ≤ free w i := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun m _ => by split <;> simp [mass_nonneg hw]))
      (Z_pos hw).le
  · exact div_nonneg (Finset.sum_nonneg (fun m _ => by split <;> simp [mass_nonneg hw]))
      (Z_pos hw).le

/-- Algebra of the common finite-size correction on the two partner probabilities.
    The spectral derivation of the correction is a separate question. -/
def corrected (η p : ℝ) := (1-η)/2 + η*p

theorem tv_scaling (η l r L R : ℝ) (hη : 0 ≤ η) :
    tv (corrected η l) (corrected η r) (1-corrected η l-corrected η r)
      (corrected η L) (corrected η R) (1-corrected η L-corrected η R) =
    η * tv l r (1-l-r) L R (1-L-R) := by
  have dif (a b : ℝ) : corrected η a - corrected η b = η*(a-b) := by unfold corrected; ring
  have vac : 1-corrected η l-corrected η r - (1-corrected η L-corrected η R) =
      η*(1-l-r-(1-L-R)) := by unfold corrected; ring
  unfold tv
  rw [dif, dif, vac, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη]
  ring

end PHYS437.RingOptimization
