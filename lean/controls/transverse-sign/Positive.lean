import TransverseTests
open PHYS437.TransverseTests

example (q : ℝ) (hq : 0 < q) :
    HasDerivAt (h 1) (-1*h 1 q / R 1 q) q := by
  have witness := (fixedAPartials (a := 1) zero_lt_one hq).1
  have _excluded : ¬ HasDerivAt (h 1) (h 1 q / R 1 q) q := by
    intro other
    obtain ⟨hh, hl, he, _⟩ := odds (a := 1) zero_lt_one hq
    have hr : 0 < R 1 q := by rw [he]; positivity
    have hn : -1 * h 1 q / R 1 q < 0 := by
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hh) hr
    exact (hn.trans (div_pos hh hr)).ne (witness.unique other)
  exact witness

#check Nat
