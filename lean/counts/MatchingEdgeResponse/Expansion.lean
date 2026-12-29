import MatchingEdgeResponse.TraceWord
import MatchingEdgeResponse.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MatchingEdgeResponse
open Finset Matrix Polynomial

variable {R : Type*} [CommRing R]

def Linear (s : Finset ℕ) : Prop := ∀ i ∈ s, i + 1 ∉ s

def Cyclic (n : ℕ) (s : Finset ℕ) : Prop :=
  Linear s ∧ ¬(0 ∈ s ∧ n - 1 ∈ s)

open scoped Classical in
private def block (w : ℕ → R) (k : ℕ) (s : Finset ℕ) : Mat R :=
  let a := ∏ i ∈ s, w i
  let b := if 0 ∈ s then 0 else a
  if Linear s then
    if k ∈ s then !![0, a; 0, b] else !![a, 0; b, 0]
  else 0

private theorem linear_insert (s : Finset ℕ) (k : ℕ) (h : s ⊆ range (k+1)) :
    Linear (insert (k+1) s) ↔ Linear s ∧ k ∉ s := by
  constructor
  · intro hx
    exact ⟨fun i hi hj => hx i (mem_insert_of_mem hi) (mem_insert_of_mem hj),
      fun hk => hx k (mem_insert_of_mem hk) (mem_insert_self _ _)⟩
  · rintro ⟨hl,hk⟩ i hi hj
    rcases mem_insert.mp hi with rfl | hi
    · rcases mem_insert.mp hj with hj | hj
      · omega
      · have := mem_range.mp (h hj)
        omega
    · rcases mem_insert.mp hj with hj | hj
      · exact hk (by rwa [← Nat.succ.inj hj])
      · exact hl i hi hj

private theorem block_step (w : ℕ → R) (k : ℕ) (s : Finset ℕ)
    (h : s ⊆ range (k+1)) :
    block w k s * transfer (w (k+1)) =
      block w (k+1) s + block w (k+1) (insert (k+1) s) := by
  classical
  have ha : k+1 ∉ s := fun hm => (Nat.lt_irrefl _) (mem_range.mp (h hm))
  by_cases hl : Linear s
  · by_cases hk : k ∈ s <;> by_cases hz : 0 ∈ s <;>
      apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [block, ha, linear_insert s k h, hl, hk, hz, transfer, Matrix.mul_apply,
        Fin.sum_univ_two, mul_comm]
  · simp [block, linear_insert s k h, hl]

open scoped Classical in
theorem trace_range (w : ℕ → R) (n : ℕ) (hn : 0 < n) :
    trace (chain ((List.range n).map w)) =
      ∑ s ∈ (range n).powerset with Cyclic n s, ∏ i ∈ s, w i := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    have aux (m : ℕ) : chain ((List.range (m+1)).map w) =
        ∑ s ∈ (range (m+1)).powerset, block w m s := by
      induction m with
      | zero =>
        rw [range_add_one, sum_powerset_insert (notMem_range_self)]
        have hl : Linear {0} := by simp [Linear]
        have he : Linear ∅ := by simp [Linear]
        simp [chain, List.range_succ, block, he, hl, transfer]
      | succ m ih =>
        have hx : chain ((List.range (m+1+1)).map w) =
            chain ((List.range (m+1)).map w) * transfer (w (m+1)) := by
          rw [List.range_succ]
          simp [chain]
        rw [hx, ih, Matrix.sum_mul, range_add_one (n:=m+1), sum_powerset_insert notMem_range_self,
          ← sum_add_distrib]
        exact sum_congr rfl fun s hs => block_step w m s (mem_powerset.mp hs)
    rw [aux, trace_sum, sum_filter]
    refine sum_congr rfl ?_
    intro s _
    by_cases hl : Linear s <;> by_cases hk : k ∈ s <;> by_cases hz : 0 ∈ s <;>
      simp [block, Cyclic, hl, hk, hz, trace_fin_two]
end MatchingEdgeResponse
