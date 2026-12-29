import MatchingEdgeResponse.Cycle
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse
open Finset Polynomial
open scoped Classical

namespace Graph
variable {V E : Type} (G : Graph V E)

def Budget (B : ℝ) (w : E → ℝ) : Prop :=
  ∀ v : V, ∀ f ∈ G.edges, v ∈ G.ends f →
    (∑ e ∈ G.edges with v ∈ G.ends e ∧ e ≠ f, w e) ≤ B

def Gains (q : ℝ) (w x : E → ℝ) : Prop :=
  ∀ e ∈ G.edges, 1 < x e / w e ∧ x e / w e ≤ 1 / q

def gainList (w x : E → ℝ) : Multiset ℝ := G.edges.val.map fun e => x e / w e

/-- The relabeling may move the marked edge and reverse the orientation.
Only the restriction of the edge map to the support matters. -/
def WeightedIso (x y : E → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm V) (τ : E → E), Set.BijOn τ G.edges G.edges ∧
    ∀ e ∈ G.edges, (G.ends e).map σ.toEmbedding = G.ends (τ e) ∧ x e = y (τ e)

structure Admissible (B q : ℝ) (w x y : E → ℝ) (e : E) : Prop where
  vertexFinite : Finite V
  budgetParam : 1 ≤ B
  gainParam : 0 < q ∧ q < 1
  connected : G.Connected
  target : e ∈ G.edges
  pos : ∀ f ∈ G.edges, 0 < w f
  xpos : ∀ f ∈ G.edges, 0 < x f
  ypos : ∀ f ∈ G.edges, 0 < y f
  gainsX : G.Gains q w x
  gainsY : G.Gains q w y
  sameGains : G.gainList w x = G.gainList w y
  baseBudget : G.Budget B w
  xBudget : G.Budget B x
  yBudget : G.Budget B y
  samePoly : G.poly G.edges x = G.poly G.edges y
  different : ¬ G.WeightedIso x y
  meanX : G.mean G.edges w < G.mean G.edges x
  meanY : G.mean G.edges w < G.mean G.edges y
  nonemptyX : G.nonemptyProb G.edges w < G.nonemptyProb G.edges x
  nonemptyY : G.nonemptyProb G.edges w < G.nonemptyProb G.edges y
  low : G.edgeProb G.edges x e < G.edgeProb G.edges w e
  high : G.edgeProb G.edges w e < G.edgeProb G.edges y e

theorem mean_derivative (A : Finset E) (w : E → ℝ) :
    G.mean A w = (derivative (G.poly A w)).eval 1 / G.Z A w := by
  unfold mean poly
  rw [map_sum, eval_finsetSum]
  congr 1
  refine sum_congr rfl ?_
  intro s _
  rw [derivative_C_mul, derivative_X_pow]
  simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_X, one_pow, mul_one]
  ring

theorem zero_edge (A : Finset E) (w : E → ℝ) (e : E) :
    G.edgeProb A w e =
      (G.Z A w - G.Z A (fun i => if i = e then 0 else w i)) / G.Z A w := by
  unfold edgeProb Z
  rw [sum_filter, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro s _
  by_cases hs : e ∈ s
  · have h : (∏ i ∈ s, if i = e then (0 : ℝ) else w i) = 0 := prod_eq_zero hs (by simp)
    simp [hs, h]
  · rw [ite_eq_right hs]
    have h : (∏ i ∈ s, if i = e then (0 : ℝ) else w i) = ∏ i ∈ s, w i :=
      prod_congr rfl fun i hi => ite_eq_right (by intro he; exact hs (he ▸ hi))
    rw [h, sub_self]

end Graph
end MatchingEdgeResponse
