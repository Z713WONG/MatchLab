import MatchingEdgeResponse.Symmetry
import MatchingEdgeResponse.Exact

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Example
open Finset Certificate

private def entry (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0

private def test : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, a, b =>
    (entry first i == entry second a) && (entry first (i+1) == entry second b)
  | k+1, i, a, b =>
    (entry first i == entry second a) && test k (i+1) b (advance 20 a b)

private theorem test_fails :
    ∀ a b : Fin 20, (succLabel 20 a = b.val ∨ succLabel 20 b = a.val) →
      test 18 0 a b = false := by decide +kernel

theorem asymmetric : ¬ring20.WeightedIso (weights first) (weights second) := by
  rintro ⟨σ,τ,ht,he⟩
  have hτ (i : ℕ) (hi : i < 20) : τ i < 20 := mem_range.mp (ht.1 (mem_range.mpr hi))
  have hE (i : ℕ) (hi : i < 20) := (he i (mem_range.mpr hi)).1
  have hW (i : ℕ) (hi : i < 20) : entry first i = entry second (τ i) := by
    have h := (he i (mem_range.mpr hi)).2
    exact Nat.cast_injective (R := ℝ) h
  have hA := iso_adj (show 3 ≤ 20 by decide) σ τ ht hE
  have chainTest (k i : ℕ) (hk : i+k+1 < 20) : test k i (τ i) (τ (i+1)) = true := by
    induction k generalizing i with
    | zero => simp [test, hW i (by omega), hW (i+1) (by omega)]
    | succ k ih =>
      have hn : τ i ≠ τ (i+2) := fun h =>
        (show i ≠ i+2 by omega) (ht.2.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h)
      have hs := advance_unique (hτ i (by omega)) (hτ (i+1) (by omega)) (hτ (i+2) (by omega))
        (hA i (by omega)) (hA (i+1) (by omega)) hn
      simp only [test, hW i (by omega), beq_self_eq_true, Bool.true_and, hs]
      exact ih (i+1) (by omega)
  have hf := test_fails ⟨τ 0, hτ 0 (by decide)⟩ ⟨τ 1, hτ 1 (by decide)⟩ (hA 0 (by decide))
  exact Bool.noConfusion (hf.symm.trans (chainTest 18 0 (by decide)))

private theorem baseValue (i : ℕ) (hi : i < 20) : weights baseline i = 1 := by
  unfold weights baseline
  rw [List.getElem?_replicate]
  simp [hi]

private theorem levels (xs : List ℕ) (hx : xs = first ∨ xs = second) (i : ℕ) (hi : i < 20) :
    weights xs i = 2 ∨ weights xs i = 3 := by
  have hl : ∀ j : Fin 20, entry first j = 2 ∨ entry first j = 3 := by decide +kernel
  have hr : ∀ j : Fin 20, entry second j = 2 ∨ entry second j = 3 := by decide +kernel
  have h : entry xs i = 2 ∨ entry xs i = 3 := by
    rcases hx with rfl | rfl
    · exact hl ⟨i,hi⟩
    · exact hr ⟨i,hi⟩
  change (entry xs i : ℝ) = 2 ∨ (entry xs i : ℝ) = 3
  rcases h with h | h <;> norm_num [h]

private theorem gains_nat (xs : List ℕ) :
    ring20.gainList (weights baseline) (weights xs) =
      ((range 20).val.map (entry xs)).map (fun x : ℕ => (x : ℝ)) := by
  rw [Graph.gainList, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i hi
  have h : i < 20 := mem_range.mp hi
  rw [baseValue i h, div_one]
  rfl

theorem gain_multiset :
    ring20.gainList (weights baseline) (weights first) =
      ring20.gainList (weights baseline) (weights second) := by
  rw [gains_nat, gains_nat]
  have h : (range 20).val.map (entry first) = (range 20).val.map (entry second) := by decide +kernel
  rw [h]

private theorem legalLevels (xs : List ℕ) (hx : xs = first ∨ xs = second) :
    (∀ i ∈ ring20.edges, 0 < weights xs i) ∧
    ring20.Gains (1/3) (weights baseline) (weights xs) ∧
    ring20.Budget 3 (weights xs) := by
  refine ⟨?_, ?_, cycle_budget _ _ (by norm_num) _ ?_⟩
  · intro i hi
    rcases levels xs hx i (mem_range.mp hi) with h | h <;> norm_num [h]
  · intro i hi
    rw [baseValue i (mem_range.mp hi)]
    rcases levels xs hx i (mem_range.mp hi) with h | h <;> norm_num [h]
  · intro i hi
    rcases levels xs hx i hi with h | h <;> norm_num [h]

theorem admissible : ring20.Admissible 3 (1/3)
    (weights baseline) (weights first) (weights second) 10 := by
  obtain ⟨xp,xg,xb⟩ := legalLevels first (Or.inl rfl)
  obtain ⟨yp,yg,yb⟩ := legalLevels second (Or.inr rfl)
  refine ⟨inferInstance, by norm_num, by norm_num, cycle_connected _, mem_range.mpr (by decide),
    ?_, xp, yp, xg, yg, gain_multiset, cycle_budget _ _ (by norm_num) _ ?_, xb, yb,
    exact_polynomials.2.1.trans exact_polynomials.2.2.symm, asymmetric,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [baseValue i (mem_range.mp hi)]
    norm_num
  · intro i hi
    rw [baseValue i hi]
    norm_num
  · rw [exact_means.1, exact_means.2.1]
    norm_num
  · rw [exact_means.1, exact_means.2.2]
    norm_num
  · unfold Graph.nonemptyProb
    rw [exact_sums.1, exact_sums.2.1]
    norm_num
  · unfold Graph.nonemptyProb
    rw [exact_sums.1, exact_sums.2.2]
    norm_num
  · rw [exact_marginals.2.1, exact_marginals.1]
    norm_num
  · rw [exact_marginals.1, exact_marginals.2.2]
    norm_num

theorem witness :
    ∃ w x y : ℕ → ℝ, ring20.Admissible 3 (1/3) w x y 10 ∧
      ring20.law ring20.edges x = ring20.law ring20.edges y ∧
      ring20.edgeProb ring20.edges y 10 - ring20.edgeProb ring20.edges x 10 = 934/3763 := by
  exact ⟨weights baseline, weights first, weights second, admissible,
    (ring20.law_eq_iff _ _ _ admissible.xpos).mpr admissible.samePoly, exact_gap⟩

end MatchingEdgeResponse.Example
