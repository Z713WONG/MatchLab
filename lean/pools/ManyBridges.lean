import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace PHYS437.ManyBridges

inductive Site
  | empty
  | dangling
  | bridge
  deriving DecidableEq

open Site

variable {α β : Type}

def mass (s : Finset α) (w : α → ℝ) (a : α → Site) (i : Site) :=
  ∑ x ∈ s with a x = i, w x

def absent (s : Finset α) (w : α → ℝ) (a : α → Site) :=
  ∑ x ∈ s with a x ≠ bridge, w x

theorem sector_partition (s : Finset α) (w : α → ℝ) (a : α → Site) :
    absent s w a = mass s w a empty + mass s w a dangling ∧
    mass s w a bridge + absent s w a = ∑ x ∈ s, w x := by
  constructor
  · simp only [mass, absent, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases a x <;> simp
  · exact Finset.sum_filter_add_sum_filter_not s (fun x => a x = bridge) w

def bridgeCount {n : ℕ} (a : Fin n → Site) :=
  ∑ i, if a i = bridge then (1 : ℝ) else 0

theorem mean_count {n : ℕ} (s : Finset α) (w : α → ℝ) (a : α → Fin n → Site) :
    (∑ x ∈ s, w x * bridgeCount (a x)) / (∑ x ∈ s, w x) =
    ∑ i, mass s w (fun x => a x i) bridge / (∑ x ∈ s, w x) := by
  simp only [bridgeCount, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    mass, Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

def oddsRatio (both neither first last : ℝ) := both * neither / (first * last)

theorem conditional_odds (b z f l : ℝ) (hb : 0 < b) (hz : 0 < z)
    (hf : 0 < f) (hl : 0 < l) :
    let p := b / (b + f)
    let q := l / (l + z)
    (p / (1-p)) / (q / (1-q)) = oddsRatio b z f l := by
  dsimp [oddsRatio]
  rw [show 1 - b / (b + f) = f / (b + f) by field_simp; ring,
      show 1 - l / (l + z) = z / (l + z) by field_simp; ring]
  field_simp

/-- The first sample carries n earlier disjoint site pairs.
    The second carries the last pair. Joint weights may correlate them. -/
def sector (s : Finset α) (t : Finset β) (w : α × β → ℝ)
    (p : α → Prop) (q : β → Prop) : ℝ := by
  classical
  exact ∑ x ∈ s ×ˢ t, if p x.1 ∧ q x.2 then w x else 0

def interaction {n : ℕ} (s : Finset α) (t : Finset β) (w : α × β → ℝ)
    (a : α → Fin n → Site) (b : β → Site) :=
  let first := fun x => ∀ i, a x i = bridge
  let none := fun x => ∀ i, a x i ≠ bridge
  let last := fun y => b y = bridge
  let noLast := fun y => b y ≠ bridge
  oddsRatio (sector s t w first last) (sector s t w none noLast)
    (sector s t w first noLast) (sector s t w none last)

theorem product_sector (s : Finset α) (t : Finset β) (u : α → ℝ) (v : β → ℝ)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] :
    sector s t (fun x => u x.1 * v x.2) p q =
      (∑ x ∈ s with p x, u x) * (∑ y ∈ t with q y, v y) := by
  rw [sector, Finset.sum_product, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : p x <;> by_cases hy : q y <;> simp [hx,hy]

theorem independent_odds {n : ℕ} (s : Finset α) (t : Finset β) (u : α → ℝ) (v : β → ℝ)
    (a : α → Fin n → Site) (b : β → Site)
    (hf : 0 < sector s t (fun x => u x.1 * v x.2) (fun x => ∀ i, a x i = bridge)
      (fun y => b y ≠ bridge))
    (hl : 0 < sector s t (fun x => u x.1 * v x.2) (fun x => ∀ i, a x i ≠ bridge)
      (fun y => b y = bridge)) :
    interaction s t (fun x => u x.1 * v x.2) a b = 1 := by
  classical
  unfold interaction oddsRatio
  dsimp only
  apply (div_eq_iff (mul_pos hf hl).ne').2
  simp only [product_sector]
  ring

end PHYS437.ManyBridges

