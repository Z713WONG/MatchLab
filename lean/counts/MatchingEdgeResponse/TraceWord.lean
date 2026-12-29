import MatchingEdgeResponse.WordInduction
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MatchingEdgeResponse

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

open Matrix
variable {R : Type*} [CommRing R]

private theorem square_left (A Z : Mat R) :
    trace (A * (A * Z)) = trace A * trace (A * Z) - det A * trace Z := by
  simp only [trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply, det_fin_two]
  ring

private theorem square_second (A B Z : Mat R) :
    trace (A * (B * (B * Z))) =
      trace B * trace (A * (B * Z)) - det B * trace (A * Z) := by
  simp only [trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply, det_fin_two]
  ring

private theorem sandwich (A B Z : Mat R) :
    trace (A * (B * (A * Z))) =
      trace (A * B) * trace (A * Z) + det A * (trace (B * Z) - trace B * trace Z) := by
  simp only [trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply, det_fin_two]
  ring

def word (A : Bool → Mat R) : List Bool → Mat R
  | [] => 1
  | x :: w => A x * word A w

theorem trace_word_congr (A B : Bool → Mat R)
    (ht : ∀ x, trace (A x) = trace (B x))
    (hd : ∀ x, det (A x) = det (B x))
    (hm : ∀ x y, trace (A x * A y) = trace (B x * B y)) (w : List Bool) :
    trace (word A w) = trace (word B w) := by
  induction w using word_induction with
  | small w h =>
    match w with
    | [] => rfl
    | [x] => simpa [word] using ht x
    | [x,y] => simpa [word] using hm x y
    | _ :: _ :: _ :: _ => simp at h
  | double x w ih ihx =>
    simp only [word] at *
    rw [square_left, square_left, ht, hd, ih, ihx]
  | second x y w ih ihx =>
    simp only [word] at *
    rw [square_second, square_second, ht, hd, ih, ihx]
  | alt x y w ih ihx ihy =>
    simp only [word] at *
    rw [sandwich, sandwich, hm, hd, ht, ih, ihx, ihy]

def letters (P Q : Mat R) (x : Bool) := if x then Q else P

theorem trace_word_swap (P Q : Mat R) (ht : trace P = trace Q) (hd : det P = det Q)
    (w : List Bool) :
    trace (word (letters P Q) w) = trace (word (letters Q P) w) := by
  apply trace_word_congr
  · intro x
    cases x <;> simp [letters, ht]
  · intro x
    cases x <;> simp [letters, hd]
  · intro x y
    have sq (A : Mat R) : trace (A * A) = trace A * trace A - det A * trace (1 : Mat R) := by
      simpa using square_left A 1
    cases x <;> cases y <;> simp only [letters, Bool.false_eq_true, ↓reduceIte]
    · rw [sq, sq, ht, hd]
    · exact trace_mul_comm _ _
    · exact trace_mul_comm _ _
    · rw [sq, sq, ht, hd]

/-- A transition is forbidden exactly when the preceding and current edges are occupied. -/
def transfer (x : R) : Mat R := !![1, x; 1, 0]

def chain (xs : List R) : Mat R := (xs.map transfer).prod

def cells (a b : R) (w : List Bool) : List R :=
  w.flatMap (fun x => if x then [b,a] else [a,b])

theorem chain_cells (a b : R) (w : List Bool) :
    chain (cells a b w) = word (letters (transfer a * transfer b) (transfer b * transfer a)) w := by
  induction w with
  | nil => simp [chain, cells, word]
  | cons x w ih =>
    unfold chain cells at *
    cases x <;> simp [word, letters, ih, mul_assoc]

theorem trace_cells_swap (a b : R) (w : List Bool) :
    trace (chain (cells a b w)) = trace (chain (cells b a w)) := by
  rw [chain_cells, chain_cells]
  apply trace_word_swap
  · exact trace_mul_comm _ _
  · rw [det_mul, det_mul, mul_comm]

end MatchingEdgeResponse
