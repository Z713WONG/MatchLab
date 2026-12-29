import MatchingEdgeResponse.Cycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MatchingEdgeResponse
namespace Certificate
open Matrix Polynomial Finset

/-- Coefficient vectors, lowest degree first. Trailing zeroes are allowed. -/
def interpret : List ℕ → ℝ[X]
  | [] => 0
  | a :: p => C (a : ℝ) + X * interpret p

def plus : List ℕ → List ℕ → List ℕ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def shift (a : ℕ) (p : List ℕ) := 0 :: p.map (a * ·)

private theorem plus_correct (p q : List ℕ) :
    interpret (plus p q) = interpret p + interpret q := by
  induction p generalizing q with
  | nil => simp [plus, interpret]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, interpret]
    | cons b q =>
      simp only [plus, interpret, Nat.cast_add, map_add, ih]
      ring

private theorem shift_correct (a : ℕ) (p : List ℕ) :
    interpret (shift a p) = C (a : ℝ) * X * interpret p := by
  have h : interpret (p.map (a * ·)) = C (a : ℝ) * interpret p := by
    induction p with
    | nil => simp [interpret]
    | cons b p ih =>
      simp only [List.map_cons, interpret, Nat.cast_mul, map_mul, ih]
      ring
  simp only [shift, interpret, Nat.cast_zero, map_zero, h]
  ring

structure Table where
  a : List ℕ
  b : List ℕ
  c : List ℕ
  d : List ℕ
  deriving DecidableEq

def step (x : ℕ) (t : Table) : Table :=
  ⟨plus t.a (shift x t.c), plus t.b (shift x t.d), t.a, t.b⟩

def table : List ℕ → Table
  | [] => ⟨[1], [], [], [1]⟩
  | x :: xs => step x (table xs)

def coefficients (xs : List ℕ) : List ℕ := plus (table xs).a (table xs).d

private def matrix (t : Table) : Mat ℝ[X] :=
  !![interpret t.a, interpret t.b; interpret t.c, interpret t.d]

private theorem table_correct (xs : List ℕ) :
    matrix (table xs) = chain (xs.map (fun a : ℕ => C (a : ℝ) * X)) := by
  induction xs with
  | nil =>
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [chain, table, matrix, interpret]
  | cons a xs ih =>
    have h : chain ((a :: xs).map (fun z : ℕ => C (z : ℝ) * X)) =
        transfer (C (a : ℝ) * X) * chain (xs.map (fun z : ℕ => C (z : ℝ) * X)) := by
      simp [chain]
    rw [h, ← ih]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [table, matrix, step, plus_correct, shift_correct, transfer,
        Matrix.mul_apply, Fin.sum_univ_two]

def weights (xs : List ℕ) (i : ℕ) : ℝ := (xs[i]?.getD 0 : ℕ)

theorem coefficients_correct {n : ℕ} (hn : 3 ≤ n) (xs : List ℕ) (h : xs.length = n) :
    (cycle hn).poly (range n) (weights xs) = interpret (coefficients xs) := by
  have hx : (List.range n).map (fun i => C (weights xs i) * X) =
      xs.map (fun a : ℕ => C (a : ℝ) * X) := by
    apply List.ext_getElem
    · simp [h]
    · intro i hi hj
      have ht : i < xs.length := by simpa using hj
      simp [weights, List.getElem?_eq_getElem ht]
  rw [cycle_transfer, hx, ← table_correct, coefficients, plus_correct]
  simp [trace_fin_two, matrix]

theorem weights_set_zero (xs : List ℕ) (k : ℕ) :
    (fun i => if i = k then (0 : ℝ) else weights xs i) = weights (xs.set k 0) := by
  funext i
  by_cases h : i = k
  · subst i
    by_cases hk : k < xs.length
    · simp [weights, List.getElem?_set, hk]
    · simp [weights, List.getElem?_eq_none (show (xs.set k 0).length ≤ k by simp; omega)]
  · simp [weights, List.getElem?_set, h, Ne.symm h]

end Certificate
end MatchingEdgeResponse
