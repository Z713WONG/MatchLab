import Std

namespace PHYS437.BridgeThreshold
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing Field.IsOrdered

/-- Pair overlap in units of the crowder volume, with the cutoff explicit. -/
noncomputable def lens (q d : R) : R :=
  open Classical in
  if d < 1+q then (2*q+2+d)*(1+q-d)^2/(2*q*q*q) else 0

theorem denom_pos {q : R} (hq : 0 < q) : 0 < 2*q*q*q :=
  mul_pos (mul_pos (mul_pos (by grind) hq) hq) hq

theorem lens_zero {q d : R} (h : 1+q ≤ d) : lens q d = 0 := by
  unfold lens
  split <;> grind

theorem lens_positive {q d : R} (hq : 0 < q) (hd : 0 ≤ d) (h : d < 1+q) :
    0 < lens q d := by
  unfold lens
  split
  · rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ (denom_pos hq)]
    have hp : 0 < 1+q-d := by grind
    have := mul_pos (show 0 < 2*q+2+d by grind) (mul_pos hp hp)
    grind
  · grind

theorem lens_contact {q : R} (hq : 0 < q) : lens q 1 = 1+3/(2*q) := by
  unfold lens
  split
  · have h := denom_pos hq
    have h' := mul_pos (show (0 : R) < 2 by grind) hq
    grind
  · grind

theorem lens_strict {q x y : R} (hq : 0 < q) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y < 1+q) : lens q y < lens q x := by
  have hp : 0 < 1+q-y := by grind
  have hp' : 0 < 1+q-x := by grind
  have h1 := mul_pos hp (show 0 < 1+q+y by grind)
  have h2 := mul_pos hp' (show 0 < 1+q+x by grind)
  have h3 := mul_pos hp (show 0 < 1+q+x by grind)
  have h4 := mul_pos hp' (show 0 < 1+q+y by grind)
  have h5 : 0 < 3*(1+q)^2 - x*x - x*y - y*y := by grind
  have h6 := mul_pos (show 0 < y-x by grind) h5
  have hd := denom_pos hq
  unfold lens
  rw [ite_eq_left hy, ite_eq_left (show x < 1+q by grind)]
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, mul_lt_mul_iff_of_pos_right (inv_pos_iff.mpr hd)]
  grind

theorem lens_antitone {q x y : R} (hq : 0 < q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    lens q y ≤ lens q x := by
  by_cases e : x = y
  · grind
  by_cases hy : y < 1+q
  · exact le_of_lt (lens_strict hq hx (by grind) hy)
  rw [lens_zero (show 1+q ≤ y by grind)]
  by_cases hx' : x < 1+q
  · exact le_of_lt (lens_positive hq hx hx')
  rw [lens_zero (show 1+q ≤ x by grind)]
  grind

/-- The axial slice of a ball with centre z0 and squared radial offset r2. -/
def inSlice (r2 z z0 radius : R) : Prop := r2 + (z-z0)^2 ≤ radius^2

theorem collinear_triple {r2 z a b c radius : R} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : inSlice r2 z a radius) (hc : inSlice r2 z c radius) :
    inSlice r2 z b radius := by
  unfold inSlice at *
  by_cases h : z ≤ b
  · have := mul_nonneg (show 0 ≤ c-b by grind) (show 0 ≤ c+b-2*z by grind)
    grind
  · have := mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ 2*z-a-b by grind)
    grind

/-- If B is at least 2+q from A then every pose is clear of B's inflated core. -/
theorem far_clearance {s q μ : R} (hq : 0 < q) (hs : 2+q ≤ s) (hm : μ ≤ 1) :
    (1+q)^2 ≤ 1+s*s-2*s*μ := by
  have := mul_nonneg (show 0 ≤ s-2-q by grind) (show 0 ≤ s+q by grind)
  have := mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ 1-μ by grind)
  grind

end PHYS437.BridgeThreshold
