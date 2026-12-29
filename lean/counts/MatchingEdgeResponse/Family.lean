import MatchingEdgeResponse.Symmetry

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Family
open Finset

def domains (n : ℕ) : List Bool :=
  List.replicate n false ++ (List.replicate (2*n) true ++
    (List.replicate (4*n) false ++ List.replicate (3*n) true))

theorem domain_length (n : ℕ) : (domains n).length = 10*n := by
  simp [domains]
  omega

def treatment (n : ℕ) (a b : ℝ) := readWeights (cells a b (domains n))

def low (n i : ℕ) : Prop :=
  ((i < 2*n ∨ (6*n ≤ i ∧ i < 14*n)) ∧ i%2 = 0) ∨
    (((2*n ≤ i ∧ i < 6*n) ∨ 14*n ≤ i) ∧ i%2 = 1)

private def run (n : ℕ) (a b : ℝ) : List ℝ := cells a b (List.replicate n false)

private theorem reverse_run (n : ℕ) (a b : ℝ) :
    cells a b (List.replicate n true) = run n b a := by
  unfold run cells
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem run_length (n : ℕ) (a b : ℝ) : (run n a b).length = 2*n := by
  simp [run, cells_length]

private theorem run_entry {i n : ℕ} (hi : i < 2*n) (a b : ℝ) :
    (run n a b)[i]? = some (if i%2 = 0 then a else b) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have r : run (n+1) a b = a :: b :: run n a b := by simp [run, cells, List.replicate_succ]
    rw [r]
    match i with
    | 0 | 1 => rfl
    | i+2 => simpa [Nat.add_mod] using ih (i := i) (by omega)

private theorem split_runs (n : ℕ) (a b : ℝ) :
    cells a b (domains n) =
    run n a b ++ (run (2*n) b a ++ (run (4*n) a b ++ run (3*n) b a)) := by
  have h (x y : List Bool) : cells a b (x ++ y) = cells a b x ++ cells a b y := by
    simp [cells]
  simp only [domains, h, reverse_run]
  rfl

open scoped Classical in
theorem treatment_entry {i n : ℕ} (hi : i < 20*n) (a b : ℝ) :
    treatment n a b i = if low n i then a else b := by
  have parity {k m : ℕ} (hm : 2*m ≤ k) : (k-2*m)%2 = k%2 := by
    calc
      _ = (k-2*m+2*m)%2 := by simp [Nat.add_mod]
      _ = k%2 := by rw [Nat.sub_add_cancel hm]
  unfold treatment readWeights
  rw [split_runs]
  by_cases h1 : i < 2*n
  · rw [List.getElem?_append_left (by rw [run_length]; omega), run_entry h1]
    simp only [Option.getD_some]
    split <;> split <;> first | rfl | (unfold low at *; omega)
  rw [List.getElem?_append_right (by rw [run_length]; omega), run_length]
  by_cases h2 : i < 6*n
  · rw [List.getElem?_append_left (by rw [run_length]; omega), run_entry (by omega)]
    simp only [Option.getD_some]
    rw [parity (by omega)]
    split <;> split <;> first | rfl | (unfold low at *; omega)
  rw [List.getElem?_append_right (by rw [run_length]; omega), run_length]
  by_cases h3 : i < 14*n
  · rw [List.getElem?_append_left (by rw [run_length]; omega), run_entry (by omega)]
    simp only [Option.getD_some]
    rw [parity (by omega), parity (by omega)]
    split <;> split <;> first | rfl | (unfold low at *; omega)
  rw [List.getElem?_append_right (by rw [run_length]; omega), run_length, run_entry (by omega)]
  simp only [Option.getD_some]
  rw [parity (by omega), parity (by omega), parity (by omega)]
  split <;> split <;> first | rfl | (unfold low at *; omega)


def ring {n : ℕ} (hn : 0 < n) := cycle (show 3 ≤ 20*n by omega)

variable {n : ℕ}

theorem family_poly (hn : 0 < n) (a b : ℝ) :
    (ring hn).poly (ring hn).edges (treatment n a b) =
    (ring hn).poly (ring hn).edges (treatment n b a) := by
  have aux (m : ℕ) (hm : 3 ≤ m) (he : m = 2*(domains n).length) :
      (cycle hm).poly (range m) (treatment n a b) =
      (cycle hm).poly (range m) (treatment n b a) := by
    subst m
    exact cycle_cells_swap a b _ (by omega)
  exact aux _ _ (by rw [domain_length]; omega)

private theorem perm_cells (w : List Bool) (a b : ℝ) :
    (cells a b w).Perm (cells b a w) := by
  induction w with
  | nil => exact List.Perm.nil
  | cons x w ih =>
    unfold cells at *
    cases x <;> simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte] <;>
      exact List.Perm.append (List.Perm.swap _ _ []) ih

theorem treatment_perm (n : ℕ) (a b : ℝ) :
    (range (20*n)).val.map (treatment n a b) = (range (20*n)).val.map (treatment n b a) := by
  rw [Finset.range_val, ← Multiset.coe_range]
  change (↑((List.range (20*n)).map (treatment n a b)) : Multiset ℝ) =
    ↑((List.range (20*n)).map (treatment n b a))
  rw [Multiset.coe_eq_coe, treatment, treatment,
    readWeights_range _ (by rw [cells_length, domain_length]; omega),
    readWeights_range _ (by rw [cells_length, domain_length]; omega)]
  exact perm_cells _ _ _

theorem family_gainList (hn : 0 < n) (W a b : ℝ) :
    (ring hn).gainList (treatment n W W) (treatment n a b) =
      (ring hn).gainList (treatment n W W) (treatment n b a) := by
  have h (x y : ℝ) : (ring hn).gainList (treatment n W W) (treatment n x y) =
      ((range (20*n)).val.map (treatment n x y)).map (fun z : ℝ => z/W) := by
    rw [Graph.gainList, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    rw [treatment_entry (mem_range.mp hi) W W, ite_self]
    rfl
  rw [h, h, treatment_perm]

theorem family_levels (hn : 0 < n) {W a b q : ℝ} (hw : 0 < W)
    (ha : W < a) (hb : W < b) (hqa : a / W ≤ 1/q) (hqb : b / W ≤ 1/q) :
    (∀ i ∈ (ring hn).edges, 0 < treatment n a b i) ∧
      (ring hn).Gains q (treatment n W W) (treatment n a b) := by
  constructor
  · intro i hi
    rw [treatment_entry (mem_range.mp hi)]
    split
    · exact hw.trans ha
    · exact hw.trans hb
  · intro i hi
    rw [treatment_entry (mem_range.mp hi) W W, ite_self,
      treatment_entry (mem_range.mp hi) a b]
    split
    · exact ⟨(one_lt_div hw).mpr ha,hqa⟩
    · exact ⟨(one_lt_div hw).mpr hb,hqb⟩

theorem family_budget (hn : 0 < n) {a b B : ℝ} (hB : 0 ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    (ring hn).Budget B (treatment n a b) := by
  apply cycle_budget _ _ hB
  intro i hi
  rw [treatment_entry hi]
  split <;> assumption

theorem target_level (hn : 0 < n) (a b : ℝ) : treatment n a b (10*n) = a := by
  rw [treatment_entry (by omega : 10*n < 20*n)]
  split
  · rfl
  · unfold low at *
    omega

theorem nonempty_strict {V E : Type} (G : Graph V E) {x w : E → ℝ} {q : ℝ}
    {e : E} (he : e ∈ G.edges) (hw : ∀ f ∈ G.edges, 0 < w f) (hg : G.Gains q w x) :
    G.nonemptyProb G.edges w < G.nonemptyProb G.edges x := by
  have h (f : E) (hf : f ∈ G.edges) : w f < x f :=
    (one_lt_div (hw f hf)).mp (hg f hf).1
  have hZ : G.Z G.edges w < G.Z G.edges x := by
    unfold Graph.Z
    apply sum_lt_sum
    · intro s hs
      have hm := ((G.mem_matchings _ _).mp hs).1
      exact prod_le_prod₀ (fun i hi => (hw i (hm hi)).le) (fun i hi => (h i (hm hi)).le)
    · refine ⟨{e},?_, by simpa using h e he⟩
      rw [Graph.mem_matchings]
      exact ⟨singleton_subset_iff.mpr he, by simp [Graph.IsMatching]⟩
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (G.Z_pos _ _ hw) hZ) _

end MatchingEdgeResponse.Family
