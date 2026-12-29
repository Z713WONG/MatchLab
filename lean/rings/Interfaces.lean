import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Measure.Filter

noncomputable section
namespace PHYS437.RingOptimization

open MeasureTheory

/-- The three letters represent gap lengths n,n+1,n+2, indexed by successive gaps. -/
abbrev Gaps := ℤ → Fin 3

def gapShift (k : ℤ) (x : Gaps) : Gaps := fun i => x (k+i)

theorem zero_interface (μ : Measure Gaps)
    (hs : ∀ k : ℤ, μ {x | gapShift k x 0 ≠ gapShift k x 1} = μ {x | x 0 ≠ x 1})
    (h0 : μ {x | x 0 ≠ x 1} = 0) : ∀ᵐ x ∂μ, ∀ i : ℤ, x i = x 0 := by
  have hall : ∀ᵐ x ∂μ, ∀ i : ℤ, x i = x (i+1) := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa [gapShift] using (hs i).trans h0
  apply hall.mono
  intro x hx i
  cases i with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih => exact (hx (Int.ofNat k)).symm.trans ih
  | negSucc k =>
    induction k with
    | zero => exact hx (-1)
    | succ k ih => exact (hx (Int.negSucc (k+1))).trans ih

def defect {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) (i : ZMod n) : ℝ :=
  if d i = d (i+1) then 0 else 1

/-- Cyclic summation of the seed recurrence. No lower bound on defect frequency. -/
theorem sparse_error {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) (D err : ZMod n → ℝ)
    {r a b : ℝ} (hr : 0 ≤ r) (hhalf : r ≤ 1/2) (hd : ∀ i, 0 ≤ D i)
    (step : ∀ i, D (i+1) ≤ r*D i + a*defect d i)
    (localErr : ∀ i, |err i| ≤ r*D i + b*defect d i) :
    ∑ i, |err i| ≤ (2*r*a + b) * ∑ i, defect d i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localErr i)
  have cyc : ∑ i, D (i+1) = ∑ i, D i := Equiv.sum_comp (Equiv.addRight 1) D
  rw [cyc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
  have hD : 0 ≤ ∑ i, D i := Finset.sum_nonneg (fun i _ => hd i)
  have hD' : ∑ i, D i ≤ 2 * (a * ∑ i, defect d i) := by
    linarith [mul_le_mul_of_nonneg_right hhalf hD]
  linarith [mul_le_mul_of_nonneg_left hD' hr]

def gamma (h l : ℝ) :=
  let t := (l/(1+l))*(h/(1+h))
  let ch := h/(1+l)
  let cl := l/(1+h)
  let wh := (h-l)/(1+2*h)
  let wl := (h-l)/(1+2*l)
  (h-l)/(1+l+h) * ((1+t)/2*(ch*wh^2+cl*wl^2)-2*t*wh*wl)

theorem quadratic_pos {a b t x y : ℝ} (ha : 0 < a) (h : a*b = t)
    (ht : 0 < t) (ht' : t < 1) (hy : 0 < y) :
    0 < (1+t)/2*(a*x^2+b*y^2)-2*t*x*y := by
  have eq : 2*a*(1+t)*((1+t)/2*(a*x^2+b*y^2)-2*t*x*y) =
      ((1+t)*a*x-2*t*y)^2 + t*(1-t)^2*y^2 := by
    rw [← h]
    ring
  have hp : 0 < 1-t := sub_pos.mpr ht'
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*a*(1+t) by positivity)
  rw [eq]
  positivity

theorem gamma_pos {h l : ℝ} (hl : 0 < l) (hh : l < h) : 0 < gamma h l := by
  have h0 := hl.trans hh
  have d := sub_pos.mpr hh
  have lt1 : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht1 : h/(1+h) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold gamma
  dsimp only
  apply mul_pos (by positivity)
  apply quadratic_pos (by positivity) _ (by positivity) _ (by positivity)
  · ring
  · exact (mul_lt_of_lt_one_left (by positivity) lt1).trans ht1

/-- Choose a wall at the origin and observe a right half-line. -/
def Walls (x : ℕ → Bool) (d : ℕ) := ∀ i, x i = x (i+1) ↔ d ∣ i

def Period (x : ℕ → Bool) (p : ℕ) := ∀ i, x (i+p) = x i

theorem wall_step {x : ℕ → Bool} {d : ℕ} (hd : 0 < d) (hw : Walls x d) (i : ℕ) :
    x (i+d) = if d%2 = 0 then !(x i) else x i := by
  have start (k : ℕ) (hk : 0 < k) (hle : k ≤ d) :
      x k = if k%2 = 0 then !(x 0) else x 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = 0
      · subst k
        simpa using ((hw 0).mpr (dvd_zero d)).symm
      have step := mt (hw k).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have ip := ih (by omega) (by omega)
      have flip : x (k+1) = !(x k) := by
        cases h₁ : x k <;> cases h₂ : x (k+1) <;> simp [h₁,h₂] at step ⊢
      rw [flip, ip]
      split_ifs <;> first | omega | simp
  induction i with
  | zero => simpa using start d hd le_rfl
  | succ i ih =>
    rw [Nat.succ_add]
    have same : x (i+d) = x (i+d+1) ↔ x i = x (i+1) := by
      rw [hw (i+d), hw i]
      exact (Nat.dvd_add_iff_left (dvd_refl d)).symm
    change x (i+d+1) = if d%2 = 0 then !(x (i+1)) else x (i+1)
    rw [ih] at same
    cases h₁ : x i <;> cases h₂ : x (i+1) <;> cases h₃ : x (i+d+1) <;>
      split_ifs at same ⊢ <;> simp [h₁,h₂,h₃] at same ⊢

theorem primitive_period {x : ℕ → Bool} {d : ℕ} (hd : 0 < d) (hw : Walls x d) :
    let p := if d%2 = 0 then 2*d else d
    Period x p ∧ ∀ k, 0 < k → Period x k → p ≤ k := by
  dsimp only
  constructor
  · intro i
    split
    · rename_i he
      rw [two_mul, ← add_assoc, wall_step hd hw, wall_step hd hw]
      simp [he]
    · rename_i ho
      simp [wall_step hd hw, ho]
  · intro k hk hp
    have dv : d ∣ k := (hw k).mp (by
      have hh := (hw 0).mpr (dvd_zero d)
      simpa [add_comm k 1] using ((hp 0).trans (hh.trans (hp 1).symm)))
    have le := Nat.le_of_dvd hk dv
    split
    · rename_i he
      have neq : k ≠ d := by
        intro e
        subst k
        have h := hp 0
        rw [wall_step hd hw] at h
        simp only [he, ↓reduceIte] at h
        cases hy : x 0 <;> simp [hy] at h
      obtain ⟨j,hj⟩ := dv
      have hj2 : 2 ≤ j := by
        by_contra! lt
        rcases (show j = 0 ∨ j = 1 by omega) with h|h <;> simp [h] at hj <;> omega
      nlinarith
    · exact le

def alternator (d : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => if d ∣ i then alternator d i else !(alternator d i)

theorem walls_realized (d : ℕ) : Walls (alternator d) d := by
  intro i
  rw [alternator.eq_2]
  by_cases hd : d ∣ i
  · simp [hd]
  · cases h : alternator d i <;> simp [hd]

end PHYS437.RingOptimization
