import Std

namespace PHYS437.BridgeReversal
open Lean.Grind Std
open Lean.Grind.Field.IsOrdered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem compareRatios {a b c d : R} (hb : 0 < b) (hd : 0 < d) :
    a/b < c/d ↔ a*d < c*b := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hb,
    show c*d⁻¹*b = (c*b)*d⁻¹ by grind, lt_mul_inv_iff_mul_lt _ _ hd]

theorem equalRatios {a b c d : R} (hb : 0 < b) (hd : 0 < d) :
    a/b = c/d ↔ a*d = c*b := by
  have h := compareRatios (a:=a) (c:=c) hb hd
  have k := compareRatios (a:=c) (c:=a) hd hb
  grind

theorem pathLoss {a b x t : R} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (ht : 1 < t) :
    (t*x)/((1+t*a)*(1+t*b)+t*x) < x/((1+a)*(1+b)+x) ↔ 1 < t*a*b := by
  have hp : 0 < t := by grind
  have hm := OrderedRing.mul_pos hp ha
  have hn := OrderedRing.mul_pos hp hb
  have hv := OrderedRing.mul_pos hp hx
  have h0 : 0 < (1+a)*(1+b) := OrderedRing.mul_pos (by grind) (by grind)
  have h1 : 0 < (1+t*a)*(1+t*b) := OrderedRing.mul_pos (by grind) (by grind)
  rw [compareRatios (by grind) (by grind), ← OrderedAdd.sub_pos_iff,
    show x*((1+t*a)*(1+t*b)+t*x) - t*x*((1+a)*(1+b)+x) =
      (x*(t-1))*(t*a*b-1) by grind,
    OrderedRing.mul_pos_iff]
  have hk := OrderedRing.mul_pos hx (OrderedAdd.sub_pos_iff.mpr ht)
  grind

end PHYS437.BridgeReversal
