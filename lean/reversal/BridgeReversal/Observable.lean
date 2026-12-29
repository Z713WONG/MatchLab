import BridgeReversal.Signs

namespace PHYS437.BridgeReversal
open Lean.Grind Std
open Lean.Grind.Field.IsOrdered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Aggregate masses of target, other occupied, and empty sectors, plus count moment. -/
structure Bath (R : Type) where
  x : R
  y : R
  n : R
  d : R

def filled (A : Bath R) := A.x + A.y
def sumMass (A : Bath R) := filled A + A.n
def prob (A : Bath R) := A.x / sumMass A
def active (A : Bath R) := filled A / sumMass A
def expected (A : Bath R) := A.d / sumMass A

def valid (A : Bath R) :=
  0 ≤ A.x ∧ 0 ≤ A.y ∧ 0 ≤ A.n ∧ 0 ≤ A.d ∧ 0 < sumMass A

def lossMargin (A B : Bath R) := A.x * (B.y + B.n) - B.x * (A.y + A.n)
def riseMargin (A B : Bath R) := filled B * A.n - filled A * B.n

theorem observables {A B : Bath R} (ha : 0 < sumMass A) (hb : 0 < sumMass B) :
    ((prob B < prob A ∧ active A < active B) ↔
      (0 < lossMargin A B ∧ 0 < riseMargin A B)) ∧
    ((prob B < prob A ∧ expected A < expected B) ↔
      (0 < lossMargin A B ∧ A.d * sumMass B < B.d * sumMass A)) ∧
    (prob B = prob A ↔ lossMargin A B = 0) ∧
    (active B = active A ↔ riseMargin A B = 0) ∧
    (expected B = expected A ↔ B.d * sumMass A = A.d * sumMass B) := by
  unfold prob active expected
  simp only [compareRatios hb ha, compareRatios ha hb, equalRatios hb ha]
  unfold lossMargin riseMargin sumMass filled
  grind

theorem strictFeasibility (box : Bath R → Prop) {A : Bath R} (ha : 0 < sumMass A) :
    (∃ B, box B ∧ 0 < sumMass B ∧ prob B < prob A ∧ active A < active B) ↔
    ∃ (B : Bath R) (h : R), box B ∧ 0 < h ∧ h ≤ sumMass B ∧
      h ≤ lossMargin A B ∧ h ≤ riseMargin A B := by
  constructor
  · rintro ⟨B,hb,hz,hp⟩
    obtain ⟨hx,ht⟩ := (observables ha hz).1.mp hp
    refine ⟨B, ?_⟩
    by_cases hl : sumMass B ≤ lossMargin A B
    · by_cases hr : sumMass B ≤ riseMargin A B
      · exact ⟨sumMass B, by grind⟩
      · exact ⟨riseMargin A B, by grind⟩
    · by_cases hr : lossMargin A B ≤ riseMargin A B
      · exact ⟨lossMargin A B, by grind⟩
      · exact ⟨riseMargin A B, by grind⟩
  · rintro ⟨B,h,hb,hp,hz,hx,ht⟩
    have hpos : 0 < sumMass B := by grind
    exact ⟨B,hb,hpos,(observables ha hpos).1.mpr (by grind)⟩

theorem eventBounds {x y xl yl xu yu : R} (hl : 0 ≤ xl) (hk : 0 ≤ yl)
    (hx : xl ≤ x) (hy : yl ≤ y) (hu : x ≤ xu) (hv : y ≤ yu)
    (hz : 0 < x+y) (ha : 0 < xl+yu) (hb : 0 < xu+yl) :
    xl/(xl+yu) ≤ x/(x+y) ∧ x/(x+y) ≤ xu/(xu+yl) := by
  have h₁ := compareRatios (a:=x) (c:=xl) hz ha
  have h₂ := compareRatios (a:=xu) (c:=x) hb hz
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hv hl
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ yu by grind)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hy (show 0 ≤ x by grind)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ y by grind)
  grind

def affine (u v t : R) := u + t*v
def quadratic (a b c d e f g h t : R) :=
  a*g - e*c + t*(a*h + b*g - e*d - f*c) + t*t*(b*h - f*d)

theorem markedSite (a b c d e f g h t : R)
    (hs : 0 < affine c d t) (ht : 0 < affine g h t) :
    (affine a b t / affine c d t < affine e f t / affine g h t ↔
      quadratic a b c d e f g h t < 0) ∧
    (affine a b t / affine c d t = affine e f t / affine g h t ↔
      quadratic a b c d e f g h t = 0) := by
  rw [compareRatios hs ht, equalRatios hs ht]
  unfold affine quadratic
  grind

end PHYS437.BridgeReversal
