import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MatchingEdgeResponse
open Finset Polynomial

/-- An edge has an unordered pair of distinct endpoints. Labels are injective on
the finite support. The vertex type will be finite in all instance theorems. -/
structure Graph (V E : Type) where
  edges : Finset E
  ends : E → Finset V
  pair : ∀ e ∈ edges, (ends e).card = 2
  simple : Set.InjOn ends edges

namespace Graph
variable {V E : Type} (G : Graph V E)

/-- No nontrivial vertex cut separates all pairs of endpoints. -/
def Connected : Prop :=
  ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
    ∃ e ∈ G.edges, ∃ a ∈ G.ends e, ∃ b ∈ G.ends e, a ∈ S ∧ b ∉ S

def IsMatching (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (G.ends e) (G.ends f)

open scoped Classical in
def matchings (A : Finset E) : Finset (Finset E) := A.powerset.filter G.IsMatching

variable (A : Finset E) (w : E → ℝ)

@[simp] theorem mem_matchings (s : Finset E) :
    s ∈ G.matchings A ↔ s ⊆ A ∧ G.IsMatching s := by
  classical
  simp [matchings]

@[simp] theorem empty_mem : ∅ ∈ G.matchings A := by simp [IsMatching]

def Z : ℝ := ∑ s ∈ G.matchings A, ∏ e ∈ s, w e

def poly : ℝ[X] :=
  ∑ s ∈ G.matchings A, C (∏ e ∈ s, w e) * X ^ s.card

def law (k : ℕ) : ℝ := (G.poly A w).coeff k / G.Z A w

open scoped Classical in
def edgeProb (e : E) : ℝ :=
  (∑ s ∈ G.matchings A with e ∈ s, ∏ f ∈ s, w f) / G.Z A w

def mean : ℝ :=
  (∑ s ∈ G.matchings A, (s.card : ℝ) * ∏ e ∈ s, w e) / G.Z A w

def nonemptyProb : ℝ := 1 - 1 / G.Z A w

theorem one_le_Z (hw : ∀ e ∈ A, 0 < w e) : 1 ≤ G.Z A w := by
  classical
  have h : ∀ s ∈ G.matchings A, 0 ≤ ∏ e ∈ s, w e :=
    fun s hs => prod_nonneg fun e he => (hw e ((G.mem_matchings A s).mp hs |>.1 <| he)).le
  simpa [Z] using single_le_sum h (G.empty_mem A)

theorem Z_pos (hw : ∀ e ∈ A, 0 < w e) : 0 < G.Z A w :=
  zero_lt_one.trans_le (G.one_le_Z A w hw)

theorem eval_one : (G.poly A w).eval 1 = G.Z A w := by
  simp only [poly, Z, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

theorem coeff_poly (k : ℕ) :
    (G.poly A w).coeff k = ∑ s ∈ G.matchings A with s.card = k, ∏ e ∈ s, w e := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow, sum_filter, @eq_comm ℕ k]

@[simp] theorem constant_one : (G.poly A w).coeff 0 = 1 := by
  classical
  rw [coeff_poly]
  have h : (G.matchings A).filter (fun s => s.card = 0) = {∅} := by
    ext s
    simp only [mem_filter, card_eq_zero, mem_singleton]
    exact ⟨And.right, fun hs => ⟨hs.symm ▸ G.empty_mem A, hs⟩⟩
  rw [h, sum_singleton, prod_empty]

theorem law_eq_iff (v : E → ℝ) (hw : ∀ e ∈ A, 0 < w e) :
    G.law A w = G.law A v ↔ G.poly A w = G.poly A v := by
  constructor
  · intro h
    have hz := congrFun h 0
    simp only [law, constant_one, one_div, inv_inj] at hz
    ext k
    have hk := congrFun h k
    unfold law at hk
    rw [← hz] at hk
    exact (div_left_inj₀ (G.Z_pos A w hw).ne').mp hk
  · intro h
    have hz := congrArg (fun p : ℝ[X] => p.eval 1) h
    simp only [eval_one] at hz
    funext k
    rw [law, law, h, hz]

end Graph
end MatchingEdgeResponse
