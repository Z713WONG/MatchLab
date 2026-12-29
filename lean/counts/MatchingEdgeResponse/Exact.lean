import MatchingEdgeResponse.Admissible
import MatchingEdgeResponse.Certificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Example
open Finset Polynomial Certificate

def ring20 := cycle (show 3 ≤ 20 by decide)
def baseline : List ℕ := List.replicate 20 1
def first : List ℕ := [2,3,3,2,3,2,2,3,2,3,2,3,2,3,3,2,3,2,3,2]
def second : List ℕ := [3,2,2,3,2,3,3,2,3,2,3,2,3,2,2,3,2,3,2,3]
def common : List ℕ := [1,50,1063,12520,89189,393670,1059157,1638140,1284046,383460,15552]
def initial : List ℕ := [1,20,170,800,2275,4004,4290,2640,825,100,2]

theorem exact_polynomials :
    ring20.poly ring20.edges (weights baseline) = interpret initial ∧
    ring20.poly ring20.edges (weights first) = interpret common ∧
    ring20.poly ring20.edges (weights second) = interpret common := by
  change (cycle (show 3 ≤ 20 by decide)).poly (range 20) _ = _ ∧ (cycle (show 3 ≤ 20 by decide)).poly (range 20) _ = _ ∧
    (cycle (show 3 ≤ 20 by decide)).poly (range 20) _ = _
  rw [coefficients_correct _ baseline (by decide), coefficients_correct _ first (by decide),
    coefficients_correct _ second (by decide)]
  exact ⟨congrArg interpret (by decide +kernel), congrArg interpret (by decide +kernel),
    congrArg interpret (by decide +kernel)⟩

theorem exact_sums :
    ring20.Z ring20.edges (weights baseline) = 15127 ∧
    ring20.Z ring20.edges (weights first) = 4876848 ∧
    ring20.Z ring20.edges (weights second) = 4876848 := by
  rw [← Graph.eval_one, ← Graph.eval_one, ← Graph.eval_one,
      exact_polynomials.1, exact_polynomials.2.1, exact_polynomials.2.2]
  norm_num [initial, common, interpret]

theorem exact_means :
    ring20.mean ring20.edges (weights baseline) = 83620/15127 ∧
    ring20.mean ring20.edges (weights first) = 34065792/4876848 ∧
    ring20.mean ring20.edges (weights second) = 34065792/4876848 := by
  rw [Graph.mean_derivative, Graph.mean_derivative, Graph.mean_derivative,
      exact_polynomials.1, exact_polynomials.2.1, exact_polynomials.2.2,
      exact_sums.1, exact_sums.2.1, exact_sums.2.2]
  norm_num [initial, common, interpret, derivative_mul]

private theorem marked (xs : List ℕ) (h : xs.length = 20) (p : List ℕ)
    (hp : coefficients (xs.set 10 0) = p) :
    ring20.edgeProb ring20.edges (weights xs) 10 =
      (ring20.Z ring20.edges (weights xs) - (interpret p).eval 1) /
        ring20.Z ring20.edges (weights xs) := by
  rw [Graph.zero_edge]
  have he : ring20.Z ring20.edges (weights (xs.set 10 0)) = (interpret p).eval 1 := by
    rw [← Graph.eval_one]
    change ((cycle (show 3 ≤ 20 by decide)).poly (range 20) _).eval _ = _
    rw [coefficients_correct _ _ (by simpa using h), hp]
  rw [← he, ← weights_set_zero]
  congr 3
  funext i
  by_cases hi : i = 10 <;> simp [hi]

theorem exact_marginals :
    ring20.edgeProb ring20.edges (weights baseline) 10 = 4181/15127 ∧
    ring20.edgeProb ring20.edges (weights first) 10 = 1121040/4876848 ∧
    ring20.edgeProb ring20.edges (weights second) 10 = 2331504/4876848 := by
  rw [marked baseline (by decide) [1,19,153,680,1820,3003,3003,1716,495,55,1] (by decide +kernel),
      marked first (by decide) [1,48,979,11060,75625,321092,834741,1257020,967854,279612,7776]
        (by decide +kernel),
      marked second (by decide) [1,47,934,10210,66875,267853,641266,856370,555604,138408,7776]
        (by decide +kernel),
      exact_sums.1, exact_sums.2.1, exact_sums.2.2]
  norm_num [interpret]

theorem exact_gap :
    ring20.edgeProb ring20.edges (weights second) 10 -
    ring20.edgeProb ring20.edges (weights first) 10 = 934/3763 := by
  rw [exact_marginals.2.1, exact_marginals.2.2]
  norm_num
end MatchingEdgeResponse.Example
