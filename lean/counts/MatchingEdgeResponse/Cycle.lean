import MatchingEdgeResponse.Expansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MatchingEdgeResponse
open Finset Matrix Polynomial
open scoped Classical

variable {n : ℕ}

def vertex (hn : 3 ≤ n) (i : ℕ) : Fin n :=
  ⟨if i < n then i else 0, by split <;> omega⟩

def cycle (hn : 3 ≤ n) : Graph (Fin n) ℕ where
  edges := range n
  ends := fun i => {vertex hn i, vertex hn (i+1)}
  pair := by
    intro i hi
    have h := mem_range.mp hi
    apply card_pair
    intro hEq
    have hval := congrArg Fin.val hEq
    simp [vertex, h] at hval
    split_ifs at hval <;> omega
  simple := by
    intro i hi j hj h
    dsimp only at h
    have h₁ : vertex hn i ∈ ({vertex hn j, vertex hn (j+1)} : Finset _) := by
      rw [← h]
      simp
    have h₂ : vertex hn j ∈ ({vertex hn i, vertex hn (i+1)} : Finset _) := by
      rw [h]
      simp
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [mem_insert, mem_singleton, Fin.ext_iff, vertex, a, b, ↓reduceIte] at h₁ h₂
    split_ifs at * <;> omega

theorem cycle_connected (hn : 3 ≤ n) : (cycle hn).Connected := by
  intro S hS hT
  by_contra hc
  have closed (i : ℕ) (hi : i < n) : vertex hn i ∈ S ↔ vertex hn (i+1) ∈ S := by
    constructor
    · intro h
      by_contra ht
      refine hc ⟨i, ?_, _, ?_, _, ?_, h, ht⟩ <;> simp [cycle, hi]
    · intro h
      by_contra ht
      refine hc ⟨i, ?_, _, ?_, _, ?_, h, ht⟩ <;> simp [cycle, hi]
  have all (i : ℕ) (hi : i < n) : vertex hn i ∈ S ↔ vertex hn 0 ∈ S := by
    induction i with
    | zero => rfl
    | succ i ih => exact (closed i (by omega)).symm.trans (ih (by omega))
  have all' (i : Fin n) : i ∈ S ↔ vertex hn 0 ∈ S := by
    have e : vertex hn i.val = i := by simp [vertex, i.isLt]
    simpa only [e] using all i.val i.isLt
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := hT
  exact hb ((all' b).mpr ((all' a).mp ha))

theorem cycle_matching (hn : 3 ≤ n) (s : Finset ℕ) (hs : s ⊆ range n) :
    (cycle hn).IsMatching s ↔ Cyclic n s := by
  constructor
  · intro h
    constructor
    · intro i hi hj
      have hm : vertex hn (i+1) ∈ (cycle hn).ends i := by simp [cycle]
      exact disjoint_left.mp (h i hi (i+1) hj (by omega)) hm (by simp [cycle])
    · rintro ⟨hi,hj⟩
      have hm : vertex hn 0 ∈ (cycle hn).ends 0 := by simp [cycle]
      exact disjoint_left.mp (h 0 hi (n-1) hj (by omega)) hm
        (by simp [cycle, vertex, show n-1+1 = n by omega])
  · rintro ⟨hl,hc⟩ i hi j hj hne
    have a := mem_range.mp (hs hi)
    have b := mem_range.mp (hs hj)
    have e : i+1 ≠ j := fun h => hl i hi (h.symm ▸ hj)
    have f : j+1 ≠ i := fun h => hl j hj (h.symm ▸ hi)
    have g : ¬(i = 0 ∧ j = n-1) := fun h => hc ⟨h.1 ▸ hi,h.2 ▸ hj⟩
    have l : ¬(j = 0 ∧ i = n-1) := fun h => hc ⟨h.1 ▸ hj,h.2 ▸ hi⟩
    apply disjoint_left.mpr
    intro x hx hy
    simp only [cycle, mem_insert, mem_singleton, Fin.ext_iff, vertex, a, b, ↓reduceIte] at hx hy
    split_ifs at * <;> omega


theorem cycle_matchings (hn : 3 ≤ n) :
    (cycle hn).matchings (range n) = (range n).powerset.filter (Cyclic n) := by
  ext s
  rw [Graph.mem_matchings, mem_filter, mem_powerset]
  exact and_congr_right fun h => cycle_matching hn s h

theorem cycle_transfer (hn : 3 ≤ n) (w : ℕ → ℝ) :
    (cycle hn).poly (range n) w =
      trace (chain ((List.range n).map fun i => C (w i) * X)) := by
  rw [trace_range _ n (by omega), Graph.poly, cycle_matchings]
  refine sum_congr rfl ?_
  intro s _
  rw [prod_mul_distrib, prod_const, map_prod]

theorem cycle_sum (hn : 3 ≤ n) (w : ℕ → ℝ) :
    (cycle hn).Z (range n) w = trace (chain ((List.range n).map w)) := by
  rw [trace_range _ n (by omega), Graph.Z, cycle_matchings]
def readWeights (xs : List ℝ) (i : ℕ) := xs[i]?.getD 0

theorem readWeights_range (xs : List ℝ) (h : xs.length = n) :
    (List.range n).map (readWeights xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [readWeights, List.getElem?_eq_getElem hj]

theorem cells_length (a b : ℝ) (w : List Bool) :
    (cells a b w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold cells at *
    cases x <;> simp [ih, Nat.mul_add]

theorem cells_map (a b : ℝ) (w : List Bool) :
    (cells a b w).map (fun t => C t * X) = cells (C a * X) (C b * X) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold cells at *
    cases x <;> simp [ih]

theorem cycle_poly_cells (a b : ℝ) (w : List Bool) (h : 2 ≤ w.length) :
    (cycle (show 3 ≤ 2 * w.length by omega)).poly (range (2 * w.length))
        (readWeights (cells a b w)) =
      trace (chain (cells (C a * X) (C b * X) w)) := by
  rw [cycle_transfer, ← cells_map]
  conv_rhs => rw [← readWeights_range (cells a b w) (cells_length a b w), List.map_map]
  rfl

theorem cycle_cells_swap (a b : ℝ) (w : List Bool) (h : 2 ≤ w.length) :
    (cycle (show 3 ≤ 2 * w.length by omega)).poly (range (2 * w.length))
        (readWeights (cells a b w)) =
    (cycle (show 3 ≤ 2 * w.length by omega)).poly (range (2 * w.length))
        (readWeights (cells b a w)) := by
  rw [cycle_poly_cells a b w h, cycle_poly_cells b a w h, trace_cells_swap]

theorem cycle_law_swap (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (w : List Bool) (h : 2 ≤ w.length) :
    (cycle (show 3 ≤ 2 * w.length by omega)).law (range (2 * w.length))
        (readWeights (cells a b w)) =
    (cycle (show 3 ≤ 2 * w.length by omega)).law (range (2 * w.length))
        (readWeights (cells b a w)) := by
  refine (Graph.law_eq_iff _ _ _ _ ?_).mpr (cycle_cells_swap a b w h)
  intro i hi
  have hi' : i < (cells a b w).length := by rw [cells_length]; exact mem_range.mp hi
  simp only [readWeights, List.getElem?_eq_getElem hi', Option.getD_some]
  have hm := List.getElem_mem hi'
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hm
  cases x <;> simp at hx <;> rcases hx with hx | hx <;> rw [hx] <;> assumption

end MatchingEdgeResponse
