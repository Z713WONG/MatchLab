import Crossings
import Threshold
import Transfer

namespace PHYS437.EarlyPhases
open Set

theorem split_closed {a b c q : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    q ∈ Icc a c ↔ q ∈ Icc a b ∨ q ∈ Icc b c := by
  constructor
  · rintro ⟨l,u⟩
    rcases le_total q b with h|h
    · exact Or.inl ⟨l,h⟩
    · exact Or.inr ⟨h,u⟩
  · rintro (⟨l,u⟩|⟨l,u⟩)
    · exact ⟨l,u.trans hb⟩
    · exact ⟨ha.trans l,u⟩

theorem eight_boxes {q : ℝ} :
    q ∈ Icc (1825876/10000000:ℝ) (1826115/10000000) ↔
    q ∈ Icc (1825876/10000000:ℝ) (1826/10000) ∨
      q ∈ Icc (1826/10000:ℝ) (1826115/10000000) :=
  split_closed (by norm_num) (by norm_num)

theorem cross79_outside :
    ∃ q ∈ Ioo (1825979461/10000000000:ℝ) (1825979462/10000000000),
      C 7 q = C 9 q ∧ 1/1000000000 < |q-182598/1000000| ∧
      q ∈ Icc (1825876/10000000:ℝ) (1826115/10000000) := by
  obtain ⟨q,⟨l,u⟩,h⟩ := cross79
  norm_num [prec] at l u
  refine ⟨q,⟨by linarith,by linarith⟩,h,?_,⟨by linarith,by linarith⟩⟩
  linarith [neg_le_abs (q-182598/1000000)]

end PHYS437.EarlyPhases
