set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MatchingEdgeResponse

/-- Every binary word reduces to length at most two by one of three local rules.
The third rule covers alternating prefixes, without a parity or boundary hypothesis. -/
theorem word_induction (P : List Bool → Prop)
    (small : ∀ w, w.length ≤ 2 → P w)
    (double : ∀ x w, P w → P (x :: w) → P (x :: x :: w))
    (second : ∀ x y w, P (x :: w) → P (x :: y :: w) → P (x :: y :: y :: w))
    (alt : ∀ x y w, P w → P (x :: w) → P (y :: w) → P (x :: y :: x :: w))
    (w : List Bool) : P w := by
  induction w using WellFounded.induction (measure (List.length (α := Bool))).wf with
  | h w ih =>
    match w with
    | [] | [_] | [_, _] => exact small _ (by simp)
    | x :: y :: z :: t =>
      have short : ∀ u : List Bool, u.length < t.length + 3 → P u :=
        fun u h => ih u h
      by_cases h : x = y
      · subst y
        exact double _ _ (short _ (by simp)) (short _ (by simp))
      by_cases k : y = z
      · subst z
        exact second _ _ _ (short _ (by simp)) (short _ (by simp))
      have e : x = z := by cases x <;> cases y <;> cases z <;> simp_all
      subst z
      exact alt _ _ _ (short _ (by simp)) (short _ (by simp)) (short _ (by simp))

end MatchingEdgeResponse
