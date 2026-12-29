import BridgeReversal.Algebra
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace PHYS437.BridgeReversal

theorem apartSymm (e f : Edge) : apart e f = apart f e := by
  apply Bool.eq_iff_iff.mpr
  simp [apart]
  grind

theorem swapZ (w : Edge → ℝ) (e f : Edge) (E : List Edge) :
    Z w (f::e::E) = Z w (e::f::E) := by
  rw [partitionDeletion, partitionDeletion, partitionDeletion, partitionDeletion]
  cases h : apart f e with
  | false => simp [h, ← apartSymm f e]; ring
  | true =>
    simp only [h, ← apartSymm f e, List.filter_cons_of_pos, partitionDeletion,
      List.filter_filter]
    simp only [Bool.and_comm]
    ring

theorem zPerm (w : Edge → ℝ) {E F : List Edge} (h : E.Perm F) : Z w E = Z w F := by
  suffices ∀ p : Edge → Bool, Z w (E.filter p) = Z w (F.filter p) by simpa using this (fun _ => true)
  induction h with
  | nil => exact fun _ => rfl
  | cons f h ih =>
    intro p
    cases hp : p f with
    | false => simp [hp, ih p]
    | true =>
      simp only [List.filter_cons_of_pos hp,partitionDeletion,List.filter_filter]
      rw [ih,ih]
  | swap e f E =>
    intro p
    cases he : p e <;> cases hf : p f <;> simp [he,hf,swapZ w e f]
  | trans _ _ ih ih' => exact fun p => (ih p).trans (ih' p)

def avoids (v : Nat) (e : Edge) : Bool := v != e.1 && v != e.2

def thin (E : List Edge) (p : Edge → Bool) : Prop :=
  ∀ f ∈ E, p f = false →
    (∀ h ∈ E, p h = false → apart f h = false) ∧
    ∃ v, ∀ h ∈ E, p h = true → apart f h = avoids v h

theorem starThin (v : Nat) (E : List Edge) : thin E (avoids v) := by
  intro f _ hf
  simp [avoids] at hf
  constructor
  · intro h _ hh
    simp [apart,avoids] at *
    grind
  · by_cases h : v = f.1
    · refine ⟨f.2, fun g _ hg => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [apart,avoids] at *
      grind
    · refine ⟨f.1, fun g _ hg => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [apart,avoids] at *
      grind

def middle (e : Edge) (E : List Edge) : Prop :=
  ∃ f ∈ E, ∃ h ∈ E, apart e f = false ∧ apart e h = false ∧ apart f h = true

theorem noMiddleThin {e : Edge} {E : List Edge} (hm : ¬ middle e E) : thin E (apart e) := by
  intro f hf he
  constructor
  · intro h hh hh'
    cases ht : apart f h with
    | false => rfl
    | true => exact False.elim (hm ⟨f,hf,h,hh,he,hh',ht⟩)
  · by_cases h : e.1 = f.1 ∨ e.2 = f.1
    · refine ⟨f.2, fun g _ hg => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [apart,avoids] at *
      grind
    · refine ⟨f.1, fun g _ hg => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [apart,avoids] at *
      grind

noncomputable def scale (t : ℝ) (w : Edge → ℝ) (f : Edge) := t * w f
noncomputable def growth (t : ℝ) (w : Edge → ℝ) (E : List Edge) := Z (scale t w) E / Z w E

theorem growthMul {w : Edge → ℝ} {E : List Edge} (t : ℝ) (hw : positive w E) :
    growth t w E * Z w E = Z (scale t w) E := quotCancel (zPositive hw)

theorem posScale {t : ℝ} {w : Edge → ℝ} {E : List Edge} (ht : 1 < t) (hw : positive w E) :
    positive (scale t w) E := fun e he => mul_pos (by linarith) (hw e he)

theorem growthPositive {t : ℝ} {w : Edge → ℝ} {E : List Edge} (ht : 1 < t) (hw : positive w E) :
    0 < growth t w E := div_pos (zPositive (posScale ht hw)) (zPositive hw)

end PHYS437.BridgeReversal
