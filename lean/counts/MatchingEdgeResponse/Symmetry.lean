import MatchingEdgeResponse.Admissible

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MatchingEdgeResponse
open Finset
open scoped Classical
variable {n : ℕ}

def succLabel (n i : ℕ) : ℕ := if i+1 < n then i+1 else 0

theorem cycle_incident (hn : 3 ≤ n) (v : Fin n) (i : ℕ) (hi : i < n) :
    v ∈ (cycle hn).ends i ↔ v.val = i ∨ v.val = succLabel n i := by
  simp only [cycle, vertex, mem_insert, mem_singleton, Fin.ext_iff, hi, ↓reduceIte, succLabel]

theorem cycle_budget (hn : 3 ≤ n) (B : ℝ) (hB : 0 ≤ B) (w : ℕ → ℝ)
    (hw : ∀ i < n, w i ≤ B) : (cycle hn).Budget B w := by
  intro v f hf hv
  let s := (cycle hn).edges.filter (fun e => v ∈ (cycle hn).ends e ∧ e ≠ f)
  have hvf := (cycle_incident hn v f (mem_range.mp hf)).mp hv
  have hs : ∀ i ∈ s, ∀ j ∈ s, i = j := by
    intro i hi j hj
    obtain ⟨hi, vi, ni⟩ := mem_filter.mp hi
    obtain ⟨hj, vj, nj⟩ := mem_filter.mp hj
    have ai := mem_range.mp hi
    have aj := mem_range.mp hj
    have af := mem_range.mp hf
    have hi' := (cycle_incident hn v i ai).mp vi
    have hj' := (cycle_incident hn v j aj).mp vj
    unfold succLabel at hvf hi' hj'
    split_ifs at * <;> omega
  suffices hh : ∑ i ∈ s, w i ≤ B by
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) hh
    ext i
    simp [s]
  by_cases h : s.Nonempty
  · obtain ⟨i,hi⟩ := h
    have hmem := mem_range.mp (mem_filter.mp hi).1
    have he : s = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => hs j hj i hi⟩
    rw [he, sum_singleton]
    exact hw i hmem
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact hB

def Adj (n i j : ℕ) : Prop := succLabel n i = j ∨ succLabel n j = i

theorem iso_adj (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (τ : ℕ → ℕ)
    (ht : Set.BijOn τ (range n) (range n))
    (he : ∀ i < n, ((cycle hn).ends i).map σ.toEmbedding = (cycle hn).ends (τ i))
    (i : ℕ) (hi : i+1 < n) : Adj n (τ i) (τ (i+1)) := by
  let v := vertex hn (i+1)
  have h1 : σ v ∈ (cycle hn).ends (τ i) := by
    rw [← he i (by omega)]
    exact mem_map.mpr ⟨v, by simp [v, cycle], rfl⟩
  have h2 : σ v ∈ (cycle hn).ends (τ (i+1)) := by
    rw [← he _ hi]
    exact mem_map.mpr ⟨v, by simp [v, cycle], rfl⟩
  have hu : i ∈ range n := mem_range.mpr (by omega)
  have hw := mem_range.mpr hi
  have ha := mem_range.mp (ht.1 hu)
  have hb := mem_range.mp (ht.1 hw)
  have hne : τ i ≠ τ (i+1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self i)) (ht.2.1 hu hw h)
  rw [cycle_incident _ _ _ ha] at h1
  rw [cycle_incident _ _ _ hb] at h2
  unfold Adj
  unfold succLabel at *
  split_ifs at * <;> omega

def advance (n a b : ℕ) : ℕ :=
  if succLabel n b = a then (if b = 0 then n-1 else b-1) else succLabel n b

theorem advance_unique {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : Adj n a b) (k : Adj n b c) (d : a ≠ c) : advance n a b = c := by
  unfold advance
  unfold Adj at h k
  unfold succLabel at *
  split_ifs at * <;> omega

end MatchingEdgeResponse
