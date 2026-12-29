import Std

namespace PHYS437.BridgeThreshold
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing Field.IsOrdered

theorem div_lt_cross {a b c d : R} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a*d < c*b := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hb]
  rw [show c*d⁻¹*b = c*b*d⁻¹ by grind, lt_mul_inv_iff_mul_lt _ _ hd]

theorem odds_probability {b n c m : R} (hb : 0 ≤ b) (hn : 0 < n) (hc : 0 ≤ c) (hm : 0 < m) :
    b / n < c / m ↔ b / (b+n) < c / (c+m) := by
  rw [div_lt_cross hn hm, div_lt_cross (by grind) (by grind)]
  grind

theorem common_end_factor {b n c m u : R} (hu : 0 < u) :
    ((u*c)/m)/((u*b)/n) = (c/b)/(m/n) := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem quotient_reweight {b n c m : R} :
    (c/m)/(b/n) = (c/b)/(m/n) := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  grind

/-- Mixture of contact and a capturing spacing. -/
def mix (ε x y : R) : R := (1-ε)*x + ε*y

theorem mix_pos {ε x y : R} (he : 0 < ε) (he' : ε < 1) (hx : 0 < x) (hy : 0 < y) :
    0 < mix ε x y := by
  have := mul_pos (show 0 < 1-ε by grind) hx
  have := mul_pos he hy
  unfold mix
  grind

/-- Choose a positive probability small enough to preserve a strict gap. -/
theorem small_mix {x y : R} (hx : 0 < x) :
    ∃ ε : R, 0 < ε ∧ ε < 1 ∧ 0 < mix ε x y := by
  let D := x+1+y*y
  have h1 := sq_nonneg (a := y)
  have h2 := sq_nonneg (a := 2*y+1)
  have hd : 0 < D := by unfold D; grind
  have hlt : x < D := by unfold D; grind
  have hp : 0 < (D-x+y)*x := mul_pos (by unfold D; grind) hx
  refine ⟨x/D, ?_, ?_, ?_⟩
  · rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hd]
    grind
  · rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hd]
    grind
  · apply (mul_lt_mul_iff_of_pos_right hd).mp
    have hcan : x/D*D = x := Field.div_mul_cancel (by grind)
    unfold mix
    grind

/-- The noncapturing site has nonbridge weights a,A. The interior site has
weights n,N and b,B. Each mixture uses the same probability in both baths. -/
theorem two_atom_reversal {a A n N b B : R} (ha : 0 < a) (hA : 0 < A)
    (hn : 0 < n) (hN : 0 < N) (hb : 0 < b) (hB : 0 < B) (gap : B/b < A/a) :
    ∃ ε : R, 0 < ε ∧ ε < 1 ∧ 0 < ε*b ∧ 0 < ε*B ∧
      0 < mix ε a n ∧ 0 < mix ε A N ∧
      ε*B / mix ε A N < ε*b / mix ε a n := by
  rw [div_lt_cross hb ha] at gap
  obtain ⟨ε, he, he', h⟩ := small_mix (y := b*N-B*n) (show 0 < b*A-B*a by grind)
  have h0 := mix_pos he he' ha hn
  have hφ := mix_pos he he' hA hN
  refine ⟨ε, he, he', mul_pos he hb, mul_pos he hB, h0, hφ, ?_⟩
  rw [div_lt_cross hφ h0]
  have := mul_pos he h
  unfold mix at *
  grind

end PHYS437.BridgeThreshold
